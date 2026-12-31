module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar.Pad
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineFitLink
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Column estimates and KT calculus

Reflecting proof, ADS hcell.

The geometric columns (chamber positions) have inverse energies
in the formula. We set up 'glass' conditions for reasonable behavior:
the deck and payment controls and carrier energies of exact price 0 suffice.
No solving, no exact constraints needed here. This file also handles
the augmented KT operator (forward, inverse) and motion of the system
on common tube spaces. See `Pad` for pointwise
algebraic identities at a stem with constraints.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc SingleTheory Mem
open Mem.Stem (car)
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [FitTheory] [SingleTheory]
variable [Through] [ThroughTheory] [KmanTheory]
variable [Degree.PairTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

-- Internal development at a fixed base of theory assumptions.

set_option linter.unusedSectionVars false

variable {A R : Type} [Reps A R] {U : Set A}
variable {C : Canopy} {e : Bool} {p q r : ℝ}
variable {i j : Clr} {X Y : Sheaf}

variable {pr : Bool} {s t : Stem} {x y : Bud}
open Classical

/-! ## Glass -/

structure Glass (s : Stem) : Prop where
  fits : ∃ e p, House s.can e p ∧ s.toBud.Fits s.can e p
  tag : Price (-c 24) s
  mass {i : Clr} : s.Active i → ExactPrice 0 (energy i s.toBud)

theorem Bench.glass (b : Bench s pr e p) : Glass s :=
  ⟨⟨_,_,b.house,b.fit⟩, b.price, b.mass⟩

theorem energy_gone (g : Glass s) (hi : ¬ s.Active i) : energy i s.toBud = 0 :=
  have ⟨_,_,_,f⟩ := g.fits
  energy_empty f (not_not.mp hi)

theorem pin_formula (s : Stem) (i k) :
    s.pins i k = (2:K)⁻¹ * budPair 1 (s.geoCol i k) s.X := by
  rw [pins_eq, inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0)]

theorem actives (h : s.can.flag = t.can.flag) : s.Active = t.Active := by
  funext i; rw [Stem.Active, h]; rfl

theorem pinned (h : s.can.flag = t.can.flag) : s.Pin = t.Pin := by
  funext i; rw [Stem.Pin, actives h, h]; rfl

theorem body_price (s : Stem) (k) : Price 0 (s.body k) := by
  rw [← show s.can.frm.rotate.col k = s.body k from rfl, ← axis_rot]
  simpa only [zero_add] using s.can.frm.price_rotate.mulVec (axis_price k)

/-- Orientation sign in the impact. -/
def front (x : K) : K := if x < 0 then -1 else 1

theorem front_price (x) : ExactPrice 0 (front x) := by
  unfold front
  split
  · exact ExactPrice.one.neg
  exact .one

theorem half_price : Price 0 (2:K)⁻¹ := by
  rw [← map_ofNat K.real, ← map_inv₀]
  exact Price.real _

namespace Glass
variable (g : Glass s)
include g

theorem clear : Clear s.toBud :=
  have ⟨_,_,h,f⟩ := g.fits
  h.clear f

theorem plain : s.X.Plain := g.clear.plain

theorem geo_plain (i k) : (s.geoCol i k).Plain :=
  have ⟨_,_,h,f⟩ := g.fits
  ((h.geo_fit f i k).cased h).plain

theorem basic : ∃ pr, s.can.Basic pr :=
  have ⟨_,_,h,_⟩ := g.fits
  have ⟨_,v,_⟩ := h.firm.valid
  ⟨_,v.basic⟩

theorem flag (i) : IntK (s.can.flag i) := have ⟨_,b⟩ := g.basic; b.flag_int i

theorem energy_inv (i) : Price 0 (energy i s.toBud)⁻¹ := by
  by_cases h : s.Active i
  · simpa only [neg_zero] using (g.mass h).inv.price
  rw [energy_gone g h, inv_zero]
  exact .zero

theorem impact (hi : s.Active i) : ExactPrice 0 (s.can.impact i) := by
  have ⟨_,b⟩ := g.basic
  simpa only [zero_add] using! (b.b_price hi).mul (front_price (s.can.flag i))

theorem impact_inv (hi : s.Active i) : Price 0 (s.can.impact i)⁻¹ := by
  simpa only [neg_zero] using (g.impact hi).inv.price

theorem peg_price (i k) : Price 0 (peg s i k) := by
  unfold peg
  split
  case isFalse => exact .zero
  rename_i hi
  have v j : Price 0 (rows s i j) := by
    simpa only [zero_add] using! (g.impact_inv hi.1).smul (body_price s j)
  have ⟨_,b⟩ := g.basic
  fin_cases k
  · exact ⟨(b.τ_price hi.1).neg,.one,.zero⟩
  · exact ⟨Price.one.neg,.zero,v _⟩
  · exact ⟨.zero,.zero,(v _).neg⟩
  · exact ⟨.zero,.zero,v _⟩

theorem packet : Price (-c 24) s.X := g.tag.1.2.2.2.2.2

theorem peg_force (i k) : Price (-c 25) (force (peg s i k) (slot i s.X)) :=
  (force_price (slot_plain i g.plain) (g.peg_price i k) ((slotEye i).price g.packet)).mono
    (by price [])

theorem geo_price (i k) : Price (-c 25) (s.geoCol i k) := by
  rw [geo_eq g.clear]
  simpa only [zero_add] using (g.energy_inv i).smul (g.peg_force i k)

theorem pin_price (i k) : Price (-c 26) (s.pins i k) := by
  rw [pin_formula]
  exact (half_price.mul (price_budPair (g.geo_plain i k) g.plain (g.geo_price i k)
    g.packet .one)).mono (by price [])

theorem ear_price : Price (-c 26) s.ears :=
  (g.clear.share_price (by price []) g.tag.1).mono (by price [])

end Glass

theorem Bench.ph_plain (b : Bench s pr e p) (i) : (s.phCol i).Plain :=
  ((ph_fit b.fit i).cased b.house).plain

theorem Bench.ph_price (b : Bench s pr e p) (i) : Price (-c 25) (s.phCol i) := by
  rw [ph_eq b.fit]
  exact ((b.tally_inv i).smul ((clockEye i).price b.glass.packet)).mono (by price [])

/-! ## Joint liftability -/

structure Testable (U : Set A) (P : A → Prop) : Prop where
  yes : DetectOn U P
  no : DetectOn U (fun a => ¬ P a)

namespace Testable

variable {B S : Type} [Reps B S] {P Q : A → Prop} {f g : A → B}

theorem cases (h : Testable U P)
    (l : LiftsOn f {a ∈ U | P a}) (m : LiftsOn f {a ∈ U | ¬ P a}) :
    LiftsOn f U :=
  .glue₂ h.yes h.no (fun _ _ => Classical.em _) l m

theorem ite [DecidablePred P] (h : Testable U P) (l : LiftsOn f U) (m : LiftsOn g U) :
    LiftsOn (fun a => if P a then f a else g a) U :=
  h.cases ((l.mono fun _ z => z.1).congr fun _ z => (ite_eq_left z.2).symm)
    ((m.mono fun _ z => z.1).congr fun _ z => (ite_eq_right z.2).symm)

theorem and (h : Testable U P) (g : Testable U Q) : Testable U (fun a => P a ∧ Q a) :=
  ⟨h.yes.and g.yes, (h.no.or g.no).congr fun _ _ => not_and_or.symm⟩

theorem inv {f : A → K} (h : Testable U P) (l : LiftsOn f U)
    (y : ∀ a ∈ U, P a → f a ≠ 0) (n : ∀ a ∈ U, ¬ P a → f a = 0) :
    LiftsOn (fun a => (f a)⁻¹) U :=
  h.cases ((l.mono fun _ z => z.1).inv fun _ z => y _ z.1 z.2)
    ((LiftsOn.const 0).congr fun _ z => by rw [n _ z.1 z.2, inv_zero])

end Testable

theorem front_lift {f : A → K} (l : LiftsOn f U) (hi : ∀ a ∈ U, IntK (f a)) :
    LiftsOn (fun a => front (f a)) U := by
  have d := (detect_int l (.const 0) hi fun _ _ => .zero).or (DetectOn.lt (.const 0) l)
  have d' : Testable U (fun a => f a < 0) :=
    ⟨.lt l (.const 0), d.congr fun _ _ => by rw [not_lt, le_iff_eq_or_lt, eq_comm]⟩
  exact d'.ite (.const (-1:K)) (.const 1)

structure Display (s : A → Stem) (U : Set A) : Prop where
  joint : Stem.Joint s U
  glass : ∀ a ∈ U, Glass (s a)

namespace Display

variable {s : A → Stem} (d : Display s U)
include d

theorem flag (i) (a) (h : a ∈ U) : IntK ((s a).can.flag i) :=
  (d.glass _ h).flag _

theorem active (i) : Testable U (fun a => (s a).Active i) :=
  let l := d.joint.flag.apply i
  ⟨.ne l (.const 0), (detect_int l (.const 0) (d.flag i) (fun _ _ => .zero)).congr
    fun _ _ => not_not.symm⟩

theorem pin (i) : Testable U (fun a => (s a).Pin i) := by
  have ha (a) (h : a ∈ U) : IntK |(s a).can.flag i| := by
    rcases abs_choice ((s a).can.flag i) with e|e <;> rw [e]
    · exact d.flag i a h
    exact (d.flag i a h).neg
  have l := (d.joint.flag.apply i).abs
  exact (d.active i).and
    ⟨detect_int l (.const _) ha (fun _ _ => .natCast _), .ne l (.const _)⟩

theorem impact (i) : LiftsOn (fun a => (s a).can.impact i) U :=
  (d.joint.b.apply i).mul (front_lift (d.joint.flag.apply i) (d.flag i))

theorem body (k) : LiftsOn (fun a => (s a).body k) U :=
  have l := d.joint.frm.post tightZ_ks3_rotate.lifts_univ
  .pi fun j => (l.apply j).apply k

theorem peg_lift (i k) : LiftsOn (fun a => peg (s a) i k) U := by
  refine (d.pin i).cases ?_ ((LiftsOn.const 0).congr fun a h => (ite_eq_right h.2).symm)
  let V := {a ∈ U | (s a).Pin i}
  have v : V ⊆ U := fun _ h => h.1
  have r j : LiftsOn (fun a => rows (s a) i j) V :=
    (((d.impact i).mono v).inv fun _ h => ((d.glass _ h.1).impact h.2.1).ne_zero).smul
      ((d.body j).mono v)
  have l : LiftsOn (fun a => table ((s a).can.τ i) (rows (s a) i) k) V := by
    fin_cases k
    · exact ((d.joint.τ.apply i).mono v).neg.pair (.const _)
    · exact .pair (.const _) (.pair (.const _) (r _))
    · exact .pair (.const _) (.pair (.const _) (r _).neg)
    · exact .pair (.const _) (.pair (.const _) (r _))
  exact l.congr fun _ h => (ite_eq_left h.2).symm

theorem clear (a) (h : a ∈ U) : Clear (s a).toBud := (d.glass a h).clear

theorem energy_joint (i) : LiftsOn (fun a => energy i (s a).toBud) U :=
  energy_lift d.clear d.joint.bud i

theorem ears : LiftsOn (fun a => (s a).ears) U :=
  share_lift d.clear d.joint.bud

theorem geo (i k) : Sheaf.Joint (fun a => (s a).geoCol i k) U := by
  have l := (d.active i).inv (d.energy_joint i) (fun _ h y => ((d.glass _ h).mass y).ne_zero)
    (fun _ h => energy_gone (d.glass _ h))
  have f := force_joint (fun _ h => slot_plain i (d.clear _ h).plain)
    (d.peg_lift i k) (slot_joint i d.joint.bud.X)
  exact (f.smulJ l).congrJ fun _ h => (geo_eq (d.clear _ h) i k).symm

theorem pins : LiftsOn (fun a => (s a).pins) U := by
  refine .pi fun i => .pi fun k => ?_
  simp only [pin_formula]
  exact (LiftsOn.const _).mul (liftsOn_budPair (fun _ h => (d.glass _ h).geo_plain i k)
    (fun _ h => (d.clear _ h).plain) (d.geo i k) d.joint.bud.X (.const _))

end Display

structure Parade (s : A → Stem) (U : Set A) : Prop where
  joint : Stem.Joint s U
  bench : ∀ a ∈ U, ∃ pr e p, Bench (s a) pr e p

namespace Parade
variable {s : A → Stem} (d : Parade s U)
include d

theorem display : Display s U :=
  ⟨d.joint, fun _ h => have ⟨_,_,_,b⟩ := d.bench _ h; b.glass⟩

theorem ph (i) : Sheaf.Joint (fun a => (s a).phCol i) U := by
  have l := (d.display.active i).inv (tally_lift d.display.clear d.joint.bud i)
    (fun _ h => have ⟨_,_,_,b⟩ := d.bench _ h; b.tally_ne)
    (fun _ h n => have ⟨_,_,_,b⟩ := d.bench _ h; tally_empty b.fit (not_not.mp n))
  exact ((clock_joint i d.joint.bud.X).smulJ l).congrJ fun _ h =>
    have ⟨_,_,_,b⟩ := d.bench _ h; (ph_eq b.fit i).symm

end Parade

/-! ## Arc regularity -/

structure Rail (s : K → Stem) : Prop where
  arc : Arc s
  glass : ∀ t ∈ delta, Glass (s t)

namespace Rail
variable {s : K → Stem} (d : Rail s)
include d

theorem root : Glass (s 0) := d.glass _ zero_mem_delta

theorem bud : Arc (fun t => (s t).toBud) := d.arc.1

theorem clear (t) (h : t ∈ delta) : Clear (s t).toBud := (d.glass t h).clear

theorem flags {t} (h : t ∈ delta) : (s t).can.flag = (s 0).can.flag := by
  funext i
  have l : Arc (fun t => (s t).can.flag i) := d.arc.2.2.1 i
  refine l.eqOn_of_eventuallyEq (.const _) ?_ h
  refine mem_nhdsZ.mpr ⟨c 25, fun t ht => ?_⟩
  have ht := (mem_disc.mp ht).price
  have td : t ∈ delta := (by simpa only [sub_zero] using ht : Price (c 25) t).high (by price [])
  have j := (l.price_sub (fun _ g => (d.glass _ g).tag.2.2.1 i) td zero_mem_delta ht).high
    (show 0 < _ by price [])
  have hj := j.abs_lt_mon
  rw [mon_zero, abs_lt] at hj
  have a := (d.glass t td).flag i
  have b := d.root.flag i
  rcases lt_trichotomy ((s t).can.flag i) ((s 0).can.flag i) with e|e|e
  · exact False.elim (not_lt_of_ge (a.add_one_le b e) (by linarith only [hj.1]))
  · exact e
  exact False.elim (not_lt_of_ge (b.add_one_le a e) (by linarith only [hj.2]))

theorem active {t} (h : t ∈ delta) : (s t).Active = (s 0).Active :=
  actives (d.flags h)

theorem pin {t} (h : t ∈ delta) : (s t).Pin = (s 0).Pin :=
  pinned (d.flags h)

theorem impact (i) : Arc (fun t => (s t).can.impact i) :=
  Arc.mul (d.arc.2.2.2.2.1 i) ((Arc.const (front ((s 0).can.flag i))).congr fun t h => by
    rw [d.flags h]; rfl)

theorem body (k) : Arc (fun t => (s t).body k) :=
  fun j => tightZ_ks3_rotate.arc d.arc.2.1 j k

theorem rows_arc (hi : (s 0).Active i) (j) : Arc (fun t => rows (s t) i j) :=
  have p t h := (d.glass t h).impact (by rw [d.active h]; exact hi)
  ((d.impact i).inv (fun t h => (p t h).price) (d.root.impact hi).low).gsmul (d.body j)

theorem peg_arc (i k) : Arc (fun t => peg (s t) i k) := by
  by_cases hi : (s 0).Pin i
  · have l : Arc (fun t => table ((s t).can.τ i) (rows (s t) i) k) := by
      fin_cases k
      · exact ⟨Arc.neg (d.arc.2.2.2.1 i), .const _⟩
      · exact ⟨.const _, .const _, d.rows_arc hi.1 _⟩
      · exact ⟨.const _, .const _, (d.rows_arc hi.1 _).gneg⟩
      · exact ⟨.const _, .const _, d.rows_arc hi.1 _⟩
    exact l.congr fun t h => by rw [peg, d.pin h, ite_eq_left hi]
  exact (Arc.const 0).congr fun t h => by rw [peg, d.pin h, ite_eq_right hi]

theorem energy_inv (i) : Arc (fun t => (energy i (s t).toBud)⁻¹) := by
  by_cases h : (s 0).Active i
  · exact (energy_arc d.clear d.bud i).inv
      (fun _ g => ((d.glass _ g).mass (by rw [d.active g]; exact h)).price)
      (d.root.mass h).low
  exact (Arc.const 0).congr fun _ g => by
    rw [energy_gone (d.glass _ g) (by rw [d.active g]; exact h), inv_zero]

theorem ears : Arc (fun t => (s t).ears) := share_arc d.clear d.bud

theorem packet : Arc (fun t => (s t).X) := Bud.eye_X.arc d.bud

theorem geo (i k) : Arc (fun t => (s t).geoCol i k) :=
  have f := force_arc (fun _ h => slot_plain i (d.clear _ h).plain) (d.peg_arc i k)
    ((slotEye i).arc d.packet)
  ((d.energy_inv i).gsmul f).congr fun _ h => (geo_eq (d.clear _ h) i k).symm

theorem pins : Arc (fun t => (s t).pins) := by
  intro i k
  simp only [pin_formula]
  exact (Arc.const _).mul (arc_budPair (fun _ h => (d.glass _ h).geo_plain i k)
    (fun _ h => (d.clear _ h).plain) (d.geo i k) d.packet (.const _))

end Rail

/-! ## Enlarging to a small ball -/

namespace Bench
variable (b : Bench s pr e p)
include b

theorem near (hx : x.Fits s.can e p) (h : Price (c 26) (x - s.toBud)) : Glass (s.put x) := by
  have px : Price (-c 24) x := by
    rw [← sub_add_cancel x s.toBud]
    exact (h.mono (by price [])).add b.tag
  refine ⟨⟨_,_,b.house,hx⟩,⟨px,b.price.2⟩, fun {i} hi => ?_⟩
  change ExactPrice 0 (energy i x)
  have d := method_lip (b.house.mEnergy i) hx b.fit (by price []) px b.tag h
  rw [← add_sub_cancel (energy i s.toBud) (energy i x)]
  exact (b.glass.mass hi).add (d.high (by price []))

theorem near_price (hx : x.Fits s.can e p) (h : Price (c 26) (x - s.toBud)) :
    Price (-c 27) ((s.put x).ears, (s.put x).pins) :=
  have g := b.near hx h
  Price.mono ⟨g.ear_price,g.pin_price⟩ (by price [])

theorem near_arc {x : K → Bud}
    (hx : ∀ t ∈ delta, (x t).Fits s.can e p) (ax : Arc x)
    (h : ∀ t ∈ delta, Price (c 26) (x t - s.toBud)) :
    Arc (fun t => ((s.put (x t)).ears, (s.put (x t)).pins)) :=
  have g : Rail (fun t => s.put (x t)) :=
    ⟨⟨ax,.const s.mark.2⟩, fun t f => b.near (hx t f) (h t f)⟩
  ⟨g.ears,g.pins⟩

end Bench

/-! ## Column sensitivity -/

theorem subtract_smul {E : Type} [AddCommGroup E] [Module K E] (a b : K) (u v : E) :
    a • u - b • v = (a-b) • u + b • (u-v) := by
  rw [sub_smul, smul_sub, ← add_sub_assoc, sub_add_cancel]

namespace Twins
variable (w : Twins s t pr e p r)
include w

theorem active : s.Active = t.Active := actives w.matched.flag

theorem pin : s.Pin = t.Pin := pinned w.matched.flag

theorem body (k) : Price (r-1) (s.body k - t.body k) := by
  have h : s.can.frm ∈ kBall (r-1) t.can.frm := ⟨r,by price [],w.d.2.1⟩
  obtain ⟨q,hq,a⟩ := tightZ_ks3_rotate.mapsTo (by price [w.min]) _ trivial h
  have g : Price q (s.body k - t.body k) := fun j => a j k
  exact g.mono hq.le

theorem τ (i) : Price r (s.can.τ i - t.can.τ i) :=
  w.d.2.2.2.1 i

theorem impact (i) : Price r (s.can.impact i - t.can.impact i) := by
  rw [Canopy.impact, Canopy.impact, w.matched.flag, ← sub_mul]
  exact ((w.d.2.2.2.2.1 i).mul (front_price (t.can.flag i)).price).mono (by price [])

theorem rows_diff (hi : s.Active i) (k) : Price (r-1) (rows s i k - rows t i k) := by
  have hj : t.Active i := w.active ▸ hi
  have a := w.left.glass.impact_inv hi
  have b := w.right.glass.impact_inv hj
  rw [rows, rows, subtract_smul, inv_sub_inv' (w.left.glass.impact hi).ne_zero
    (w.right.glass.impact hj).ne_zero]
  exact Price.add
    ((((a.mul (w.impact i).sub_symm).mul b).smul (body_price s k)).mono (by price []))
    ((b.smul (w.body k)).mono (by price []))

theorem peg_diff (i k) : Price (r-1) (peg s i k - peg t i k) := by
  rw [peg, peg, ← w.pin]
  split
  case isFalse =>
    rw [sub_self]
    exact .zero
  rename_i hi
  unfold table
  fin_cases k <;>
    simp [Prod.mk_sub_mk, neg_add_eq_sub]
  · exact ⟨(w.symm.τ i).mono (by price []),.zero,.zero⟩
  · exact ⟨.zero,.zero,w.rows_diff hi.1 _⟩
  · exact ⟨.zero,.zero,(w.rows_diff hi.1 _).sub_symm⟩
  · exact ⟨.zero,.zero,w.rows_diff hi.1 _⟩

theorem tally_diff (i) : Price (r - 2*c 25) (tally i s.toBud - tally i t.toBud) :=
  w.diff (w.left.house.mTally i)

/- The mass and tally vanish at inactive slots. For column sensitivity it
suffices to subtract on active slots. -/

theorem packet : Price r (s.X - t.X) :=
  w.bud_diff.2.2.2.2.2

theorem peg_force (i k) : Price (r - 2*c 25)
    (force (peg s i k) (slot i s.X) - force (peg t i k) (slot i t.X)) := by
  have x := w.left.glass
  have y := w.right.glass
  have u := slot_plain i x.plain
  have v := slot_plain i y.plain
  have dx : Price r (slot i s.X - slot i t.X) := by
    have h := (slotEye i).price w.packet
    rwa [(slotEye i).sub] at h
  rw [force_subtract u v]
  exact Price.add
    ((force_price u (w.peg_diff i k) ((slotEye i).price x.packet)).mono (by price []))
    ((force_price (u.sub v) (y.peg_price i k) dx).mono (by price []))

theorem geo (i k) : Price (r-c 26) (s.geoCol i k - t.geoCol i k) := by
  by_cases h : s.Pin i
  case neg =>
    rw [Stem.geoCol, Stem.geoCol, ← w.pin, ite_eq_right h, ite_eq_right h, sub_self]
    exact .zero
  have x := w.left.glass
  have y := w.right.glass
  have a := x.energy_inv i
  have b := y.energy_inv i
  have d := w.diff (w.left.house.mEnergy i)
  rw [geo_eq x.clear, geo_eq y.clear, subtract_smul, inv_sub_inv' (x.mass h.1).ne_zero
    (y.mass (w.active ▸ h.1)).ne_zero]
  exact Price.add
    ((((a.mul d.sub_symm).mul b).smul (x.peg_force i k)).mono (by price []))
    ((b.smul (w.peg_force i k)).mono (by price []))

theorem ph (i) : Price (r-c 26) (s.phCol i - t.phCol i) := by
  by_cases h : s.Active i
  case neg =>
    rw [Stem.phCol, Stem.phCol, ← w.active, ite_eq_right h, ite_eq_right h, sub_self]
    exact .zero
  have a := w.left.tally_inv i
  have b := w.right.tally_inv i
  have dx := (clockEye i).price w.packet
  rw [(clockEye i).sub] at dx
  rw [ph_eq w.left.fit, ph_eq w.right.fit, subtract_smul,
    inv_sub_inv' (w.left.tally_ne h) (w.right.tally_ne (w.active ▸ h))]
  have mt := (a.mul (w.tally_diff i).sub_symm).mul b
  exact Price.add
    ((mt.smul ((clockEye i).price w.left.glass.packet)).mono (by price []))
    ((b.smul dx).mono (by price []))

end Twins

namespace Tram
variable {s : K → Stem} (g : Tram s pr e p)
include g

theorem rail : Rail s := ⟨g.arc, fun _ h => (g.bench _ h).glass⟩

theorem ph (i) : Arc (fun t => (s t).phCol i) := by
  by_cases hi : (s 0).Active i
  case neg =>
    exact (Arc.const 0).congr fun t h => by rw [Stem.phCol, g.rail.active h, ite_eq_right hi]
  have l : Low 10 (tally i (s 0).toBud) := by
    simpa only [inv_inv, neg_neg] using (g.root.tally_inv i).inv (inv_ne_zero (g.root.tally_ne hi))
  have a := (tally_arc g.rail.clear g.rail.bud i).inv_of_price_sub
    (fun t h => ((g.twins h).tally_diff i).mono (by price [])) l
  exact (a.gsmul ((clockEye i).arc g.rail.packet)).congr fun _ h =>
    (ph_eq (g.bench _ h).fit i).symm

end Tram

/-! ## The forward KT system -/

theorem fit_sum {ι : Type} {d : Finset ι} {X : ι → Sheaf}
    (h : ∀ i, Sheaf.Fits C e p (X i)) : Sheaf.Fits C e p (∑ i ∈ d, X i) := by
  induction d using Finset.induction_on
  · rw [Finset.sum_empty]; exact .zero
  · rename_i i d g ih
    rw [Finset.sum_insert g]
    exact (h i).add ih

theorem joint_sum {ι : Type} {d : Finset ι} {X : A → ι → Sheaf}
    (h : ∀ i, Sheaf.Joint (fun t => X t i) U) :
    Sheaf.Joint (fun t => ∑ i ∈ d, X t i) U := by
  induction d using Finset.induction_on
  · simp only [Finset.sum_empty]
    exact .zeroJ
  · rename_i i d g ih
    simp only [Finset.sum_insert g]
    exact (h i).addJ ih

theorem cols_fit (h : House s.can e p) (hs : s.toBud.Fits s.can e p) (a) :
    Sheaf.Fits s.can e p (s.cols a) :=
  fit_sum fun i => (fit_sum fun k => (h.geo_fit hs i k).smul _).add ((ph_fit hs i).smul _)

theorem cols_add (s : Stem) (a b) : s.cols (a+b) = s.cols a + s.cols b := by
  simp only [Stem.cols, Aux.add_geo, Aux.add_phase, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  rw [add_add_add_comm]

theorem cols_smul (s : Stem) (t : K) (a) : s.cols (t • a) = t • s.cols a := by
  simp only [Stem.cols, Aux.smul_geo, Aux.smul_phase, Pi.smul_apply, smul_eq_mul, mul_smul,
    Finset.smul_sum, smul_add]

/-- Assemble residual and constraint outputs, respecting active flags.
Uses no data about the stem besides flags. -/
def lodge (s : Stem) (lock : Bool) (a : Aux) (X : Sheaf) (n : Word) (g : GeoVec) (f : Word) :
    Aux where
  y := { a.y with
    b := if lock then a.geo 1 1 else a.y.b
    nu := fun i => if s.Active i then n i else a.y.nu i
    X := X }
  geo i := if s.Pin i then g i else a.geo i
  phase i := if s.Active i then f i else a.phase i

theorem lodge_flag (h : s.can.flag = t.can.flag) : lodge s = lodge t := by
  funext lock a X n g f
  rw [lodge, actives h, pinned h]
  rfl

theorem out_eq (s : Stem) (lock) (a) :
    s.out lock a = lodge s lock a (s.dG a.y + s.cols a) (s.dEars a.y)
      (s.dPins a.y) (s.phaseTest a.y.X) := by cases lock <;> rfl

section
variable (s : Stem) (lock : Bool)

theorem lodge_add (a b X Y n m g h f l) :
    lodge s lock (a+b) (X+Y) (n+m) (g+h) (f+l) =
      lodge s lock a X n g f + lodge s lock b Y m h l := by
  unfold lodge
  refine Aux.ext (Bud.ext rfl ?_ rfl rfl (funext fun i => ?_) rfl)
    (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Aux.add_y, Bud.add_b, Bud.add_nu, Aux.add_geo, Aux.add_phase, Pi.add_apply] <;>
    split <;> rfl

theorem lodge_sub (a b X Y n m g h f l) :
    lodge s lock a X n g f - lodge s lock b Y m h l =
      lodge s lock (a-b) (X-Y) (n-m) (g-h) (f-l) := by
  rw [sub_eq_iff_eq_add, ← lodge_add]
  simp only [sub_add_cancel]

theorem lodge_smul (t : K) (a X n g f) :
    lodge s lock (t • a) (t • X) (t • n) (t • g) (t • f) =
      t • lodge s lock a X n g f := by
  unfold lodge
  refine Aux.ext (Bud.ext rfl ?_ rfl rfl (funext fun i => ?_) rfl)
    (funext fun i => ?_) (funext fun i => ?_) <;>
    dsimp only [Aux.smul_y, Bud.smul_b, Bud.smul_nu, Aux.smul_geo, Aux.smul_phase, Pi.smul_apply] <;>
    split <;> rfl

private theorem price_if {E : Type} [Prices E] {p : Prop} [Decidable p] {x y : E}
    (hx : Price q x) (hy : Price q y) : Price q (if p then x else y) := by split <;> assumption

theorem lodge_price {a X n g f} (ha : Price q a) (hx : Price q X)
    (hn : Price q n) (hg : Price q g) (hf : Price q f) : Price q (lodge s lock a X n g f) := by
  obtain ⟨hy,u,v⟩ := Aux.price_iff.mp ha
  obtain ⟨l,b,w,W,N,_⟩ := Bud.price_iff.mp hy
  exact ⟨⟨l, price_if (u _ _) b, w, W, (fun i => price_if (hn i) (N i)), hx⟩,
    (fun i => price_if (hg i) (u i)), fun i => price_if (hf i) (v i)⟩

private theorem arc_if {E : Type} [Arcs E] {p : Prop} [Decidable p] {x y : K → E}
    (hx : Arc x) (hy : Arc y) : Arc (fun t => if p then x t else y t) := by split <;> assumption

theorem lodge_arc {a X n g f} (ha : Arc a) (hx : Arc X)
    (hn : Arc n) (hg : Arc g) (hf : Arc f) :
    Arc (fun t => lodge s lock (a t) (X t) (n t) (g t) (f t)) := by
  obtain ⟨hy,u,v⟩ := Aux.arc_iff.mp ha
  obtain ⟨l,b,w,W,N,_⟩ := Bud.arc_iff.mp hy
  exact ⟨⟨l, arc_if (u _ _) b, w, W, (fun i => arc_if (hn i) (N i)), hx⟩,
    (fun i => arc_if (hg i) (u i)), fun i => arc_if (hf i) (v i)⟩

end

/-- Pairing form of the finite-number constraints. -/
theorem Bench.out_pair (b : Bench s pr e p) (lock) {a : Aux} (h : a.Fits s.can e p) :
    s.out lock a = lodge s lock a (s.dG a.y + s.cols a) (difZ share s.toBud a.y)
      (fun i k => budPair 1 (s.geoCol i k) a.y.X) (fun i => budPair 1 (s.phCol i) a.y.X) := by
  rw [out_eq, b.dPins h, dEars_eq, funext (ph_test s _)]

namespace Bench

variable (b : Bench s pr e p)
include b

theorem out_fit (lock) {a : Aux} (h : a.Fits s.can e p) : (s.out lock a).Fits s.can e p := by
  rw [out_eq]
  exact ⟨h.lam,h.W,(b.nodal.dG h).add (cols_fit b.house b.fit _)⟩

theorem out_add (lock) {a c : Aux} (ha : a.Fits s.can e p) (hc : c.Fits s.can e p) :
    s.out lock (a+c) = s.out lock a + s.out lock c := by
  rw [b.out_pair (a := a+c) _ (ha.add hc), b.out_pair _ ha, b.out_pair _ hc, ← lodge_add,
    cols_add, Aux.add_y, Bud.add_X, b.nodal.dG_add ha hc, add_add_add_comm,
    b.house.mShare.add b.fit ha hc]
  simp only [budPair_bilinear.add_right]
  rfl

theorem out_smul (lock) {a : Aux} (ha : a.Fits s.can e p) (t : K) :
    s.out lock (t • a) = t • s.out lock a := by
  rw [b.out_pair (a := t • a) _ (ha.smul t), b.out_pair _ ha, ← lodge_smul,
    cols_smul, Aux.smul_y, Bud.smul_X, b.nodal.dG_smul ha, smul_add,
    b.house.mShare.smul b.fit ha]
  simp only [budPair_bilinear.smul_right]
  rfl

theorem cols_price {a : Aux} (ha : Price q a) : Price (q + -c 25) (s.cols a) :=
  Price.sum fun i _ => (Price.sum fun k _ => (ha.2.1 i k).smul (b.glass.geo_price i k)).add
    ((ha.2.2 i).smul (b.ph_price i))

theorem out_price (lock) {a : Aux} (ha : a.Fits s.can e p) (pa : Price q a) :
    Price (q-c 27) (s.out lock a) := by
  rw [b.out_pair _ ha]
  have md := b.house.mShare.price b.fit ha b.tag pa.1
  have x := (b.house.clear ha).plain
  have px := (Bud.price_iff.mp pa.1).2.2.2.2.2
  exact lodge_price _ _ (pa.mono (by price []))
    ((b.nodal.price ha pa.1).1.add ((b.cols_price pa).mono (by price [])))
    (md.mono (by price []))
    (fun i k => (price_budPair (b.glass.geo_plain i k) x (b.glass.geo_price i k) px .one).mono
      (by price []))
    (fun i => (price_budPair (b.ph_plain i) x (b.ph_price i) px .one).mono (by price []))

end Bench

theorem Twins.cols (w : Twins s t pr e p r) {a : Aux} (ha : Price q a) :
    Price (q+(r-c 26)) (s.cols a - t.cols a) := by
  rw [Stem.cols, Stem.cols, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← smul_sub]
  refine (Price.sum fun k _ => ?_).add ((ha.2.2 i).smul (w.ph i))
  rw [← smul_sub]
  exact (ha.2.1 i k).smul (w.geo i k)

theorem Twins.out (w : Twins s t pr e p r) (lock)
    {a : Aux} (ha : a.Fits s.can e p) (pa : Price q a) :
    Price (q+r-c 27) (s.out lock a - t.out lock a) := by
  rw [w.left.out_pair _ ha, w.right.out_pair _ (w.pass ha),
    ← lodge_flag w.matched.flag, lodge_sub, sub_self, add_sub_add_comm]
  have px := (Bud.price_iff.mp pa.1).2.2.2.2.2
  have e {X Y : Sheaf} (hx : X.Plain) (hy : Y.Plain) (d : Price (r-c 26) (X-Y)) :
      Price (q+r-c 27) (budPair 1 X a.y.X - budPair 1 Y a.y.X) := by
    rw [← budPair_bilinear.sub_left]
    exact (price_budPair (hx.sub hy) (w.left.house.clear ha).plain d px .one).mono (by price [])
  exact lodge_price _ _ .zero
    (Price.add ((w.diff_d w.left.house.mG ha pa.1).mono (by price []))
      ((w.cols pa).mono (by price [])))
    ((w.diff_d w.left.house.mShare ha pa.1).mono (by price []))
    (fun i k => e (w.left.glass.geo_plain i k) (w.right.glass.geo_plain i k) (w.geo i k))
    (fun i => e (w.left.ph_plain i) (w.right.ph_plain i) (w.ph i))

namespace Tram
variable {s : K → Stem} (g : Tram s pr e p)
include g

theorem cols {a : K → Aux} (ha : Arc a) : Arc (fun t => (s t).cols (a t)) :=
  Arc.gsum fun i _ =>
    (Arc.gsum fun k _ => (ha.2.1 i k).gsmul (g.rail.geo i k)).gadd
      ((ha.2.2 i).gsmul (g.ph i))

theorem out {a : K → Aux}
    (fa : ∀ t ∈ delta, (a t).Fits (s t).can e p)
    (ha : Arc a) (pa : ∀ t ∈ delta, Price q (a t)) (lock) :
    Arc (fun t => (s t).out lock (a t)) := by
  have y := Aux.eye_y.arc ha
  have x := Bud.eye_X.arc y
  have f t h := ((g.bench t h).house.clear (fa t h)).plain
  have v := g.trail fa y (fun t h => (pa t h).1)
  have pins : Arc (fun t i k => budPair 1 ((s t).geoCol i k) (a t).y.X) :=
    fun i k => arc_budPair (fun t h => (g.rail.glass t h).geo_plain i k) f
      (g.rail.geo i k) x (.const _)
  have phases : Arc (fun t i => budPair 1 ((s t).phCol i) (a t).y.X) :=
    fun i => arc_budPair (fun t h => (g.bench t h).ph_plain i) f (g.ph i) x (.const _)
  refine (lodge_arc (s 0) lock ha ((g.root.house.mG.arc_diff g.self v).gadd (g.cols ha))
    (g.root.house.mShare.arc_diff g.self v) pins phases).congr fun t h => ?_
  rw [← lodge_flag (g.rail.flags h)]
  exact ((g.bench t h).out_pair _ (fa t h)).symm

end Tram

namespace Parade
variable {s : A → Stem} (d : Parade s U)
include d

theorem cols {a : A → Aux} (l : Aux.Joint a U) :
    Sheaf.Joint (fun t => (s t).cols (a t)) U :=
  joint_sum fun i =>
    (joint_sum fun k => (d.display.geo i k).smulJ ((l.geo.apply i).apply k)).addJ
      ((d.ph i).smulJ (l.phase.apply i))

theorem lodge_joint (lock) {a X n g f} (la : Aux.Joint a U)
    (lx : Sheaf.Joint X U) (ln : LiftsOn n U) (lg : LiftsOn g U) (lf : LiftsOn f U) :
    Aux.Joint (fun t => lodge (s t) lock (a t) (X t) (n t) (g t) (f t)) U := by
  have b : LiftsOn (fun t => if lock then (a t).geo 1 1 else (a t).y.b) U := by
    split
    · exact (la.geo.apply 1).apply 1
    exact la.y.b
  exact ⟨⟨la.y.lam,b,la.y.w,la.y.W,
    .pi fun i => (d.display.active i).ite (ln.apply i) (la.y.nu.apply i), lx⟩,
    .pi fun i => (d.display.pin i).ite (lg.apply i) (la.geo.apply i),
    .pi fun i => (d.display.active i).ite (lf.apply i) (la.phase.apply i)⟩

end Parade

theorem out_joint {s : A → Stem} {a : A → Aux}
    (h : ∀ t ∈ U, ∃ pr p, (s t).Ready pr p ∧ (a t).Fits (s t).can pr p)
    (ls : Stem.Joint s U) (la : Aux.Joint a U)
    (pa : ∀ t ∈ U, Price q (a t)) (lock) :
    Aux.Joint (fun t => (s t).out lock (a t)) U := by
  have d : Parade s U :=
    ⟨ls, fun t ht => have ⟨_,_,b,_⟩ := h t ht; ⟨_,_,_,b,le_rfl⟩⟩
  have l := lifting_of h ls la.y (fun t ht => (pa t ht).1)
  have x t (ht : t ∈ U) : (a t).y.X.Plain :=
    have ⟨_,_,b,f⟩ := h t ht
    (House.clear (b.deck.housed le_rfl) f).plain
  have y i t (ht : t ∈ U) : ((s t).phCol i).Plain :=
    have ⟨_,_,_,b⟩ := d.bench t ht
    b.ph_plain i
  have pins := LiftsOn.pi fun i => LiftsOn.pi fun k =>
    liftsOn_budPair (fun t ht => (d.display.glass t ht).geo_plain i k) x (d.display.geo i k)
      la.y.X (.const 1)
  have phases := LiftsOn.pi fun i => liftsOn_budPair (y i) x (d.ph i) la.y.X (.const 1)
  refine (d.lodge_joint lock la (l.dG.addJ (d.cols la)) l.share pins phases).congr fun t ht => ?_
  obtain ⟨_,_,b,f⟩ := h t ht
  exact (Bench.out_pair ⟨b,le_rfl⟩ _ f).symm

/-! ## Inverting -/

variable {lock : Bool}

theorem Bench.solid (b : Bench s pr e p) : Solid (Aux.Fits s.can e p) where
  zero := .zero
  add := Aux.Fits.add
  smul := Aux.Fits.smul
  priced {a} ha :=
    have ⟨p,hp⟩ := b.house.solid.priced ha
    have ⟨q,hq⟩ := exists_price (a.geo,a.phase)
    ⟨min p q,hp.mono (min_le_left ..),hq.mono (min_le_right ..)⟩
  closed _ h := b.house.solid.closed fun r =>
    have ⟨y,hy,g⟩ := h r
    ⟨y.y,hy,g.1⟩

namespace Bench

variable (b : Bench s pr e p) (k : s.Kit pr e lock p)
include b k

theorem link : Solid.Link (Aux.Fits s.can e p) (s.back pr lock) where
  add hx hy := by
    have h := k.back_out ((k.back hx).add (k.back hy))
    rwa [b.out_add _ (k.back hx) (k.back hy), k.out_back hx, k.out_back hy] at h
  smul hx t := by
    have h := k.back_out ((k.back hx).smul t)
    rwa [b.out_smul _ (k.back hx), k.out_back hx] at h
  cost := ⟨-c 29,fun h g => by rw [← sub_eq_add_neg]; exact k.price h g⟩

theorem back_sub {a d : Aux} (ha : a.Fits s.can e p) (hd : d.Fits s.can e p) :
    s.back pr lock (a-d) = s.back pr lock a - s.back pr lock d :=
  (b.link k).sub b.solid ha hd

theorem residual {a d : Aux} (ha : a.Fits s.can e p) (hd : d.Fits s.can e p) :
    s.back pr lock (d - s.out lock a) = s.back pr lock d - a := by
  rw [b.back_sub k hd (b.out_fit lock ha), k.back_out ha]

end Bench

theorem Twins.pass_aux (w : Twins s t pr e p r) {a : Aux} (ha : a.Fits s.can e p) :
    a.Fits t.can e p :=
  w.pass ha

theorem Twins.back (w : Twins s t pr e p r) (k : s.Kit pr e lock p) (l : t.Kit pr e lock p)
    {a : Aux} (ha : a.Fits s.can e p) (pa : Price q a) :
    Price (q+r - 3*c 29) (s.back pr lock a - t.back pr lock a) := by
  have h := w.pass_aux ha
  have f := w.symm.pass_aux (l.back h)
  have g := w.symm.out lock (l.back h) (l.price h pa)
  rw [l.out_back h] at g
  rw [← w.left.residual k f ha]
  exact (k.price (ha.sub (w.left.out_fit lock f)) g).mono (by price [])

namespace Tram
variable {s : K → Stem} (g : Tram s pr e p) (k : ∀ t ∈ delta, (s t).Kit pr e lock p)
include g k

/-- Approximate the inverse by successive corrections with the
frozen inverse on a common tube space. The residual after one
step is small in price; apply induction to that data instead. -/
theorem approximate (n : ℕ)
    {b : K → Aux} (fb : ∀ t ∈ delta, (b t).Fits (s t).can e p)
    (ab : Arc b) (pb : ∀ t ∈ delta, Price q (b t)) :
    ∃ a, Arc a ∧ ∀ t ∈ delta, Price (q+n-c 29) ((s t).back pr lock (b t) - a t) := by
  induction n generalizing q b with
  | zero =>
    refine ⟨_,.const 0,fun t h => ?_⟩
    rw [Nat.cast_zero, add_zero, sub_zero]
    exact (k t h).price (fb t h) (pb t h)
  | succ n ih =>
    have k₀ := k 0 zero_mem_delta
    have f t h := (g.twins h).pass_aux (fb t h)
    let d t := (s 0).back pr lock (b t)
    have ad : Arc d := (g.root.link k₀).arc g.root.solid f ab
    have fd t h := (g.twins h).symm.pass_aux (k₀.back (f t h))
    have pd t h := k₀.price (f t h) (pb t h)
    let l t := b t - (s t).out lock (d t)
    have al : Arc l := ab.gsub (g.out fd ad pd lock)
    have pl t (h : t ∈ delta) : Price (q+1) (l t) := by
      have u := (g.twins h).symm.out lock (k₀.back (f t h)) (pd t h)
      rw [k₀.out_back (f t h)] at u
      exact u.mono (by price [])
    obtain ⟨a,aa,pa⟩ := ih (fun t h => (fb t h).sub ((g.bench t h).out_fit lock (fd t h))) al pl
    refine ⟨_,ad.gadd aa,fun t h => ?_⟩
    rw [← sub_sub, ← (g.bench t h).residual (k t h) (fd t h) (fb t h), Nat.cast_succ]
    exact (pa t h).mono (by price [])

theorem back
    {b : K → Aux} (fb : ∀ t ∈ delta, (b t).Fits (s t).can e p)
    (ab : Arc b) (pb : ∀ t ∈ delta, Price q (b t)) :
    Arc (fun t => (s t).back pr lock (b t)) := by
  choose a ha pa using (fun n => g.approximate k n fb ab pb)
  refine ArcLimitZ.arc ha (fun t h r => ?_)
  obtain ⟨N,hN⟩ := exists_nat_gt (r+c 29-q)
  refine (Filter.eventually_ge_atTop N).mono (fun n hn => ?_)
  have v : (N:ℝ) ≤ n := Nat.cast_le.mpr hn
  exact (pa n t h).sub_symm.mono (by price [v, hN])

end Tram

theorem travels {s : K → Stem} (g : Tram s pr e p) : Stem.Travels s pr e p where
  cols := ⟨g.rail.geo,g.ph,g.rail.ears⟩
  out := g.out
  back hl hs := g.back (fun t h => (hs t h).atKit g.root.permit hl)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar
