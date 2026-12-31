module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortArch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Bar
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MemBudOps
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.CommonEmptyKmanAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcRender

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove

/-!
# Profile envelopes and physical equations

Reflecting proof (ADS hcell). Packages for liftability, price and analyticity of
packet synthesis in the chart and application of physical operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped ZoomCalc.ZMove ZoomCalc.ZMove.Side

/-!
## Joint liftability for packet encoding

Reflecting proof. For harmonic labels we guard packet transforms, which
might have problematic liftability exactly where some inputs vanish.
The same issue doesn't arise for carriers thanks to the discrete flags.
-/

section
open ZoomCalc

open Pack

section
variable {P R : Type} [Reps P R] {U : Set P}

/-- Both the yes and no answer are detectable. -/
def Check (U : Set P) (p : P → Prop) : Prop :=
  DetectOn U p ∧ DetectOn U (¬p ·)

namespace Check

variable {p q : P → Prop}

theorem congr (h : Check U p) (e : ∀ t ∈ U, p t ↔ q t) : Check U q :=
  ⟨h.1.congr e, h.2.congr fun _ ht => (e _ ht).not⟩

theorem not (h : Check U p) : Check U (¬p ·) :=
  ⟨h.2, h.1.congr fun _ _ => not_not.symm⟩

theorem and (h : Check U p) (g : Check U q) : Check U (fun t => p t ∧ q t) :=
  ⟨h.1.and g.1, (h.2.or g.2).congr fun _ _ => not_and_or.symm⟩

theorem imp (h : Check U p) (g : Check U q) : Check U (fun t => p t → q t) :=
  (h.and g.not).not.congr fun _ _ => by simp

theorem all {ι : Type} [Finite ι] {p : ι → P → Prop} (h : ∀ i, Check U (p i)) :
    Check U (fun t => ∀ i, p i t) :=
  ⟨.forall_finite fun i => (h i).1,
    (.exists_countable (fun i => (h i).2) : DetectOn U (fun t => ∃ i, ¬p i t)).congr
      fun _ _ => not_forall.symm⟩

theorem ieq [Zoom] {f g : P → K} (a : LiftsOn f U) (b : LiftsOn g U)
    (ai : ∀ t ∈ U, IntK (f t)) (bi : ∀ t ∈ U, IntK (g t)) :
    Check U (fun t => f t = g t) := by
  refine ⟨(DetectOn.lt (a.sub b).abs (.const 1)).congr ?_, .neK a b⟩
  intro t ht
  rcases lt_trichotomy (f t) (g t) with h|h|h
  · refine iff_of_false ?_ h.ne
    rw [abs_of_neg (sub_neg.mpr h)]
    linarith [(ai t ht).add_one_le (bi t ht) h]
  · simp [h]
  · refine iff_of_false ?_ h.ne'
    rw [abs_of_pos (sub_pos.mpr h)]
    linarith [(bi t ht).add_one_le (ai t ht) h]

theorem inz [Zoom] {f : P → K} (a : LiftsOn f U) (ai : ∀ t ∈ U, IntK (f t)) :
    Check U (fun t => f t ≠ 0) :=
  (ieq a (.const _) ai (fun _ _ => .zero)).not

variable {A B : Type} [Reps A B]

theorem comp (h : Check U p) {g : A → P} {V} (l : LiftsOn g V) (m : Set.MapsTo g V U) :
    Check V (fun a => p (g a)) :=
  ⟨h.1.comp l m, h.2.comp l m⟩

theorem split (h : Check U p) {f : P → A}
    (a : LiftsOn f {t ∈ U | p t}) (b : LiftsOn f {t ∈ U | ¬p t}) : LiftsOn f U :=
  .glue₂ h.1 h.2 (fun _ _ => Classical.em _) a b

theorem on (h : Check U p) [Zero A] {f : P → A}
    (a : LiftsOn f {t ∈ U | p t}) (b : ∀ t ∈ U, ¬p t → f t = 0) : LiftsOn f U :=
  h.split a ((LiftsOn.const 0).congr fun _ ht => (b _ ht.1 ht.2).symm)

end Check

variable [Zoom]

/-- Liftable family for encoding/decoding, without keeping track of widths. -/
structure Ramp (U : Set P) (ell : P → K) (L : P → Line) (g : P → Chirps) : Prop where
  ell : LiftsOn ell U
  L : LiftsOn L U
  g (j) : LiftsOn (fun t : P × K => g t.1 j t.2) {t | t.1 ∈ U}

namespace Ramp

variable [Kinematics] {ell : P → K} {L : P → Line} {g : P → Chirps}

local instance : Nonempty RayRow := ⟨⟨1, 0, 0, 0⟩⟩

theorem render (h : Ramp U ell L g) {a : P → Sheets}
    (l : ∀ j, LiftsOn (fun t : P × K × Y => a t.1 j t.2.1 t.2.2) {t | t.1 ∈ U})
    (w : ∀ t ∈ U, ∃ s p r e, TunedPair s p r e (ell t) (L t) (g t) ∧
      p + |r| ≤ 10 ∧ ∀ j, CutWeb p r e (a t j)) :
    LiftsOn (fun t : P × Sp => (L t.1).render (ell t.1) (g t.1) (a t.1) t.2) {t | t.1 ∈ U} := by
  choose! s p r e wp using w
  simp only [Line.render, Finset.sum_apply]
  refine LiftsOn.sum fun j _ => ?_
  exact (Kinematics.lift_packOne
    (show TuneLift U s p r e ell L (fun t => g t j) from
      ⟨fun _ ht => (wp _ ht).1 j, ⟨10, fun _ ht => (wp _ ht).2.1⟩,
        h.ell, h.L, (h.g j).mono (fun _ ht => ht.1)⟩) j
    (fun _ ht => (wp _ ht).2.2 j) ((l j).mono (fun _ ht => ht.1))).mono
      (fun _ ht => ⟨ht, trivial⟩)

theorem recover (h : Ramp U ell L g) {a : P → Rad}
    (l : LiftsOn (fun t : P × Sp => a t.1 t.2) {t | t.1 ∈ U})
    (w : ∀ t ∈ U, ∃ s p r e, TunedPair s p r e (ell t) (L t) (g t) ∧
      p + |r| ≤ 10 ∧ Tube p s (a t)) (j) :
    LiftsOn (fun t : P × K × Y =>
      (L t.1).recover (ell t.1) (g t.1) (a t.1) j t.2.1 t.2.2) {t | t.1 ∈ U} := by
  choose! s p r e wp using w
  exact (Kinematics.lift_unpackOne
    (show TuneLift U s p r e ell L (fun t => g t j) from
      ⟨fun _ ht => (wp _ ht).1 j, ⟨10, fun _ ht => (wp _ ht).2.1⟩,
        h.ell, h.L, (h.g j).mono (fun _ ht => ht.1)⟩) j
    (fun _ ht => (wp _ ht).2.2) (l.mono (fun _ ht => ht.1))).mono
      (fun _ ht => ⟨ht, trivial⟩)

end Ramp
end

variable [Request] [Design] [Block] {P R : Type} [Reps P R] {U : Set P}

/-- Liftable family of envelopes supported in a fixed large ball. -/
structure WallLet (U : Set P) (a : P → Pattern KC) : Prop where
  lifts : LiftsOn (fun t : P × K × Y => a t.1 t.2.1 t.2.2) {t | t.1 ∈ U}
  size : ∀ t ∈ U, ∀ ψ y, a t ψ y ≠ 0 → Price (-3) y

namespace WallLet

variable {a b : P → Pattern KC}

theorem web (l : LiftsOn (fun t : P × K × Y => a t.1 t.2.1 t.2.2) {t | t.1 ∈ U})
    (w : ∀ t ∈ U, ∃ p q s, s ≤ 3 ∧ Web p q s (a t)) :
    WallLet U a :=
  ⟨l, fun _ ht ψ y nz =>
    let ⟨_, _, _, g, h⟩ := w _ ht
    (h.support ψ y nz).mono (neg_le_neg g)⟩

variable [KIPTheory]

theorem kip (h : WallLet U a) (g : WallLet U b) :
    LiftsOn (fun t : P × K => kip2 (a t.1 t.2) (b t.1 t.2)) {t | t.1 ∈ U} :=
  liftsOn_kip2 (p := -3) (by zmove [h.lifts]; zside) (by zmove [g.lifts]; zside)
    (fun _ ht _ nz _ => h.size _ ht _ _ nz)

theorem alongside (h : WallLet U a) (g : WallLet U b) :
    WallLet U (fun t ψ => Mem.alongside (a t ψ) (b t ψ)) where
  lifts := by unfold Mem.alongside; zmove [h.kip g, h.lifts]; zside
  size t ht ψ y nz := h.size _ ht ψ _ (fun z => nz (by simp [Mem.alongside, z]))

omit [KIPTheory] in
theorem sub (h : WallLet U a) (g : WallLet U b) :
    WallLet U (fun t ψ => a t ψ - b t ψ) where
  lifts := h.lifts.sub g.lifts
  size t ht ψ y nz := by
    by_cases z : a t ψ y = 0
    · exact g.size _ ht ψ _ fun z' => nz (by simp [z, z'])
    exact h.size _ ht _ _ z

theorem across (h : WallLet U a) (g : WallLet U b) :
    WallLet U (fun t ψ => Mem.across (a t ψ) (b t ψ)) :=
  g.sub (h.alongside g)

end WallLet

theorem wall_phys {β f : P → K} {a : P → Y → KC} {y : P → Y}
    (lb : LiftsOn β U) (lf : LiftsOn f U) (fp : ∀ t ∈ U, 0 < f t)
    (la : LiftsOn (fun t : P × Y => a t.1 t.2) {t | t.1 ∈ U}) (ly : LiftsOn y U) :
    LiftsOn (fun t => qPhys (β t) (f t) (a t) (y t)) U := by
  simp only [qPhys, Pi.smul_apply, qDil, inv_inv]
  have ls := lf.sqrt.inv (fun _ ht => (K.sqrt_pos.mpr (fp _ ht)).ne')
  zmove [ls, lb, lf, la, ly]; zside

theorem wall_std {β f : P → K} {a : P → Y → KC} {y : P → Y}
    (lb : LiftsOn β U) (lf : LiftsOn f U)
    (fp : ∀ t ∈ U, β t ≠ 0 ∧ 0 < f t)
    (la : LiftsOn (fun t : P × Y => a t.1 t.2) {t | t.1 ∈ U}) (ly : LiftsOn y U) :
    LiftsOn (fun t => qStd (β t) (f t) (a t) (y t)) U := by
  simp only [qStd, Pi.smul_apply, qDil]
  have ls := (lb.abs.mul lf).sqrt.inv (fun _ ht =>
    (K.sqrt_pos.mpr (mul_pos (abs_pos.mpr (fp _ ht).1) (fp _ ht).2)).ne')
  zmove [ls, lf, la, ly]; zside

variable [Loom] {Q S : Type} [Reps Q S] {V : Set Q}

theorem Vars.Joint.port_comp {z : P → Vars} (h : Joint z U) {f : Q → P} (l : LiftsOn f V)
    (m : Set.MapsTo f V U) : Joint (fun t => z (f t)) V where
  m i j := by zmove [h.m, l] <;> zside [m]
  f i j := by zmove [h.f, l] <;> zside [m]
  u i j := by zmove [h.u, l] <;> zside [m]
  nu := h.nu.comp l m
  b := h.b.comp l m
  geo := h.geo.comp l m
  harm j := by zmove [h.harm, l] <;> zside [m]

theorem Venue.port_visit_zero (v : Venue) : v.Visit 0 where
  toFit := .zero
  small := High.zero
  fsmall := Price.zero
  flip_small i := by simp
  fder i j ψ := by
    change Price 0 (difZ (fun _ => (0:K)) ψ 1)
    rw [difZ_const]; exact Price.zero

namespace Seat

theorem Stop.nil {s : Seat} {primary r sat p z}
    (g : s.Stop primary r sat p z) : s.Stop primary r sat p 0 :=
  ⟨g.toSound, g.aperture, g.top, Venue.port_visit_zero _⟩

theorem Joint.port_comp {s : P → Seat} (h : Joint s U) {f : Q → P} (l : LiftsOn f V)
    (m : Set.MapsTo f V U) :
    Joint (fun t => s (f t)) V where
  base := h.base.port_comp l m
  menu := {
    ell := h.menu.ell.comp l m
    frm := h.menu.frm.comp l m
    flag := h.menu.flag.comp l m
    τ := h.menu.τ.comp l m
    β := h.menu.β.comp l m
    sign := h.menu.sign.comp l m
    w := h.menu.w.comp l m
    W := by zmove [h.menu.W, l] <;> zside [m]
    χ := h.menu.χ.comp l m
  }

/-- Liftable family of seat visits. -/
structure Hall (U : Set P) (s : P → Seat) (primary : Bool) (z : P → Vars) : Prop where
  stop : ∀ t ∈ U, ∃ r sat p, (s t).Stop primary r sat p (z t)
  seat : Joint s U
  disp : Vars.Joint z U

namespace Hall

variable {s : P → Seat} {primary : Bool} {z : P → Vars} (h : Hall U s primary z)
include h

theorem comp {f : Q → P} (l : LiftsOn f V) (m : Set.MapsTo f V U) :
    Hall V (fun t => s (f t)) primary (fun t => z (f t)) :=
  ⟨fun _ ht => h.stop _ (m ht), h.seat.port_comp l m, h.disp.port_comp l m⟩

theorem mono {D} (m : D ⊆ U) : Hall D s primary z :=
  h.comp .id fun _ ht => m ht

theorem flag (i) (t) (ht : t ∈ U) : IntK ((s t).flag i) :=
  let ⟨_, _, _, g⟩ := h.stop t ht
  g.valid.basic.flag_int i

theorem active (i) : Check U (fun t => (s t).Active i) :=
  Check.inz (h.seat.menu.flag.apply i) (h.flag i)

theorem nil : Hall U s primary (fun _ => 0) :=
  ⟨fun _ ht =>
    let ⟨_, _, _, g⟩ := h.stop _ ht
    ⟨_, _, _, g.nil⟩, h.seat, .zero⟩

theorem phase {w : P → Word} (l : LiftsOn w U) :
    LiftsOn (fun t => (s t).phase (w t)) U := by
  unfold Menu.phase dotProduct
  zmove [h.seat.menu.χ, l]

local notation "x[" t "]" => Seat.atZ (s t) (z t)

theorem base_u (i j) : WallLet U (fun t => (s t).base.u i j) :=
  .web (h.seat.base.u i j) (by
    intro t ht
    obtain ⟨_, _, _, g⟩ := h.stop t ht
    refine ⟨_, _, _, ?_, (g.payload.base_shape.u i).web j⟩
    obtain ⟨l, _, a⟩ := g.payload.cwidths i
    linarith [g.floor, port_top])

theorem zu (i j) : WallLet U (fun t => (z t).u i j) :=
  .web (h.disp.u i j) (by
    intro t ht
    obtain ⟨_, _, _, g⟩ := h.stop t ht
    refine ⟨_, _, _, ?_, (g.visit.u i).web j⟩
    obtain ⟨l, _, a⟩ := g.payload.cwidths i
    linarith [g.floor, port_top])

variable [KIPTheory]

theorem excess : Vars.Joint (fun t => (s t).excess (z t)) U :=
  { Vars.Joint.zero with u := fun i j => ((h.base_u i j).alongside (h.zu i j)).lifts }

theorem actual : Vars.Joint (fun t => x[t]) U := by
  refine { h.seat.base.add h.disp with u := fun i j => ?_ }
  have b := h.base_u i j
  have a := b.across (h.zu i j)
  dsimp only [atZ]
  zmove [a.kip a, a.lifts, b.lifts]; zside

theorem ramp (i) : Ramp U (fun t => (s t).ell) (fun t => (s t).line i)
    (fun t => (s t).g x[t] i) where
  ell := h.seat.menu.ell
  L := liftsOn_line_iff.mpr
    ⟨h.seat.menu.frm, h.seat.menu.τ.apply i, h.seat.menu.β.apply i⟩
  g j := by unfold Menu.g; zmove [h.seat.menu.β, h.actual.f]; zside

variable [PayloadTheory]

theorem u (i j) : WallLet U (fun t => (x[t]).u i j) :=
  .web (h.actual.u i j) (by
    intro t ht
    obtain ⟨_, _, _, g⟩ := h.stop t ht
    refine ⟨_, _, _, ?_, (g.skin.shape.u i).web j⟩
    obtain ⟨l, _, a⟩ := g.payload.cwidths i
    linarith [g.floor, port_top])

variable [BowlTheory] {i : Clr}

theorem naked (hi : ∀ t ∈ U, (s t).Active i) (j) :
    WallLet U (fun t => (s t).naked x[t] i j) := by
  refine .web ?_ ?_
  · simp only [Menu.naked, Bowl.as_phys, Menu.bowl]
    apply wall_phys
    · zmove [h.seat.menu.β]; zside
    · zmove [h.actual.f]; zside
    · intro t ht
      obtain ⟨_, _, _, g⟩ := h.stop _ ht
      exact (g.freq (hi _ ht) _ _).1
    · zmove [h.actual.u]; zside
    · exact .snd (.snd .id)
  · intro t ht
    obtain ⟨_, _, _, g⟩ := h.stop _ ht
    refine ⟨_, _, _, ?_, g.naked (hi t ht) j⟩
    obtain ⟨l, _, a⟩ := g.payload.cwidths i
    linarith [g.floor, port_top]

theorem base_naked (hi : ∀ t ∈ U, (s t).Active i) (j) :
    WallLet U (fun t => (s t).naked (s t).base i j) := by
  simpa only [port_atZ_zero] using h.nil.naked hi j

variable [MoldTheory]

theorem tint (hi : ∀ t ∈ U, (s t).Active i) (j) :
    LiftsOn (fun t : P × K => (s t.1).tint x[t.1] i j t.2) {t | t.1 ∈ U} := by
  have k := (h.naked hi j).kip (h.base_naked hi j)
  have n : LiftsOn (fun t => if j = 0 then 1 else (s t).sign i) U := by
    split_ifs
    · exact .const _
    · exact h.seat.menu.sign.apply i
  unfold Seat.tint
  refine LiftsOn.smul (LiftsOn.div ?_ k.norm ?_) (LiftsOn.mul ?_ k)
  · exact n.comp (.fst .id) (fun _ ht => ht)
  · intro t ht e
    obtain ⟨_, _, _, g⟩ := h.stop _ ht
    have a := g.hue (hi _ ht) j t.2
    simp [Seat.tint, e] at a
  · exact (h.phase (.const (Stem.car i))).comp (.fst .id) fun _ ht => ht

theorem amp (hi : ∀ t ∈ U, (s t).Active i) (j) :
    WallLet U (fun t => (s t).amp x[t] i j) where
  lifts := by
    unfold Seat.amp
    zmove [h.actual.m, h.tint hi j, (h.naked hi j).lifts]; zside
  size t ht ψ y nz := (h.naked hi j).size t ht ψ y fun e => nz (by simp [Seat.amp, e])

variable [Kinematics] [WallTheory]

theorem pack_active (hi : ∀ t ∈ U, (s t).Active i) :
    LiftsOn (fun t : P × Sp => (s t.1).pack x[t.1] i t.2) {t | t.1 ∈ U} := by
  unfold Seat.pack
  refine (h.ramp i).render (a := fun t => (s t).amp x[t] i) (fun j => (h.amp hi j).lifts) ?_
  intro t ht
  obtain ⟨r, sat, p, g⟩ := h.stop _ ht
  refine ⟨_, _, _, _, g.walls.tuned g.panorama (hi t ht), ?_, fun j => ?_⟩
  · have w := (g.bounds g.panorama (Stem.car i)).2.2
    unfold Venue.pc
    rw [abs_of_nonneg (by linarith [g.floor])]
    linarith [g.top_r, port_top]
  · have l := Venue.pc_mono (v := (s t).venue r sat p) g.panorama.ge i
    exact (g.skin.amp i j).mono l (by linarith) (by linarith)

theorem pack (i) :
    LiftsOn (fun t : P × Sp => (s t.1).pack x[t.1] i t.2) {t | t.1 ∈ U} := by
  refine ((h.active i).comp (.fst .id) (fun _ ht => ht)).on ?_ ?_
  · have g := h.mono (D := {t ∈ U | (s t).Active i}) fun _ ht => ht.1
    exact g.pack_active fun _ ht => ht.2
  · intro t ht hi
    obtain ⟨_, _, _, g⟩ := h.stop _ ht
    rw [g.pack_off hi]; rfl

end Hall
end Seat
end

/-!
## Joint liftability, harmonic packets

Reflecting proof. Here the guards handle possible boundaries of sets
of labels. This completes joint liftability of waves.
-/

section
open ZoomCalc

variable [Request] [Design] [Block] [Loom]

open Pack

variable {P R : Type} [Reps P R] {U : Set P} {w : P → Word}

theorem Check.both (l : LiftsOn w U) (wi : ∀ t ∈ U, IntWord (w t)) (i) :
    Check U (fun t => Stem.car i = w t) :=
  (Check.all fun j => Check.ieq (.const _) (l.apply j)
      (fun _ _ => (port_car_short i).int j) (fun _ ht => wi _ ht j)).congr
    (fun _ _ => funext_iff.symm)

theorem Check.harm (l : LiftsOn w U) (wi : ∀ t ∈ U, IntWord (w t)) :
    Check U (fun t => Harm (w t)) :=
  Check.all fun _ => (Check.both l wi _).not

theorem port_avg {a : P → Word} (l : LiftsOn w U) (k : LiftsOn a U)
    (n : ∀ t ∈ U, w t ≠ 0) :
    LiftsOn (fun t => Canopy.avg (w t) (a t)) U := by
  unfold Canopy.avg
  refine LiftsOn.div ?_ ?_ ?_
  · zmove [l, k]
  · zmove [l]
  · intro t ht
    obtain ⟨i, h⟩ : ∃ i, w t i ≠ 0 := not_forall.mp (fun h => n t ht (funext h))
    exact (Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, Finset.mem_univ _, abs_pos.mpr h⟩).ne'

namespace Seat.Hall

variable {s : P → Seat} {primary : Bool} {z : P → Vars}
    (h : Hall U s primary z) (l : LiftsOn w U)
include h l

theorem pure (wi : ∀ t ∈ U, IntWord (w t)) :
    Check U (fun t => (s t).board.Pure (w t)) := by
  have k i := Check.inz (l.apply i) (fun t ht => wi t ht i)
  have a i := h.seat.menu.flag.apply i
  exact Check.all fun i => Check.all fun j =>
    (k i).imp ((k j).imp (Check.ieq (a i) (a j) (h.flag i) (h.flag j)))

theorem lineH (hp : ∀ t ∈ U, (s t).board.Positive (w t)) :
    LiftsOn (fun t => (s t).lineH (w t)) U :=
  have n := fun t ht => (hp t ht).1.ne_zero
  liftsOn_line_iff.mpr
    ⟨h.seat.menu.frm, port_avg l h.seat.menu.τ n, port_avg l h.seat.menu.β n⟩

local notation "x[" t "]" => Seat.atZ (s t) (z t)
local notation "B[" t "]" => Menu.bowlH (Seat.toMenu (s t)) x[t] (w t)

theorem β (hp : ∀ t ∈ U, (s t).board.Positive (w t)) :
    LiftsOn (fun t => (B[t]).β) U :=
  (liftsOn_line_iff.mp (h.lineH l hp)).2.2

omit l in
theorem freq_can {y : P → Vars} (a : Vars.Joint y U) (i) :
    LiftsOn (fun t : P × K => ((s t.1).can (y t.1)).f i t.2) {t | t.1 ∈ U} := by
  dsimp only [Menu.can]
  refine LiftsOn.div ?_ ?_ ?_
  · exact ((a.f i 0).add (a.f i 1)).div (.const 2) (fun _ _ => by norm_num)
  · zmove [h.seat.menu.ell]; zside
  · intro t ht
    obtain ⟨_, _, _, g⟩ := h.stop _ ht
    exact pow_ne_zero _ g.ell_pos.ne'

variable [KIPTheory]

theorem freqH :
    LiftsOn (fun t : P × K => (B[t.1]).f t.2) {t | t.1 ∈ U} := by
  dsimp only [Menu.bowlH, Canopy.F]
  zmove [h.freq_can h.actual, l, h.seat.menu.ell] <;> zside

theorem rampH (hp : ∀ t ∈ U, (s t).board.Positive (w t)) :
    Ramp U (fun t => (s t).ell) (fun t => (s t).lineH (w t))
      (fun t => (s t).gH x[t] (w t)) where
  ell := h.seat.menu.ell
  L := h.lineH l hp
  g j := by unfold Menu.gH; zmove [h.β l hp, h.freqH l]; zside

theorem harm (wi : ∀ t ∈ U, IntWord (w t)) (j) :
    LiftsOn (fun t : P × K × Y => (x[t.1]).harm (w t.1) j t.2.1 t.2.2)
      {t | t.1 ∈ U} := by
  zmove [h.actual.harm, l] <;> zside [wi]

variable [WallTheory]

theorem ampH (hp : ∀ t ∈ U, (s t).board.Positive (w t)) (j) :
    LiftsOn (fun t : P × K × Y => (s t.1).ampH x[t.1] (w t.1) j t.2.1 t.2.2)
      {t | t.1 ∈ U} := by
  simp only [Menu.ampH, Pi.smul_apply, Bowl.as_phys]
  refine LiftsOn.smul ?_ ?_
  · exact (h.phase l).comp (.fst .id) fun _ ht => ht
  have ha := h.harm l (fun _ ht => (hp _ ht).1.1.int) j
  apply wall_phys
  · zmove [h.β l hp]; zside
  · zmove [h.freqH l]; zside
  · intro t ht
    obtain ⟨_, _, _, g⟩ := h.stop _ ht
    exact (g.walls.freqH (hp _ ht) _).1
  · zmove [ha]; zside
  · exact .snd (.snd .id)

variable [Kinematics] [PayloadTheory]

theorem packH_positive (hp : ∀ t ∈ U, (s t).board.Positive (w t))
    (hu : ∀ t ∈ U, (s t).board.Pure (w t)) :
    LiftsOn (fun t : P × Sp => (s t.1).packH x[t.1] (w t.1) t.2) {t | t.1 ∈ U} := by
  unfold Menu.packH
  refine (h.rampH l hp).render (a := fun t => (s t).ampH x[t] (w t)) (h.ampH l hp) ?_
  intro t ht
  obtain ⟨_, _, _, g⟩ := h.stop _ ht
  refine ⟨_, _, _, _, g.walls.tunedH g.panorama (hp t ht) (hu t ht), ?_,
    ((g.pair_ampH _).cut_mono (Venue.pw_mono g.panorama.ge _)).web⟩
  rw [abs_of_nonneg (by linarith [g.floor])]
  linarith [(g.bounds g.panorama (w t)).2.2, g.top_r, port_top]

variable [GenericTheory] [IntegrationTheory]

omit [Kinematics] [WallTheory] in
theorem guard (wi : ∀ t ∈ U, IntWord (w t)) :
    Guard (fun t => (x[t]).harm (w t)) U := by
  refine Guard.sheets (fun j => (h.harm l wi j).mono fun _ ht => ht.1) 3 ?_
  intro t ht j
  obtain ⟨_, _, _, g⟩ := h.stop _ ht
  refine ⟨_, _, ((g.skin.shape.harm _).web j).mono le_rfl le_rfl ?_⟩
  obtain ⟨lo, _, a⟩ := g.payload.widths (w t)
  linarith [g.floor, port_top]

theorem packH (wi : ∀ t ∈ U, IntWord (w t)) :
    LiftsOn (fun t : P × Sp => (s t.1).packH x[t.1] (w t.1) t.2) {t | t.1 ∈ U} := by
  refine ((h.guard l wi).comp (.fst .id) (fun _ ht => ht)).lifts 120 ?_ ?_
  · let V := {t ∈ U | (x[t]).harm (w t) ≠ 0}
    have m : V ⊆ U := fun _ ht => ht.1
    have ph t (ht : t ∈ V) : (s t).board.Positive (w t) ∧ (s t).board.Pure (w t) :=
      let ⟨_, _, _, g⟩ := h.stop _ ht.1
      (g.skin.shape.shot ht.2).2.2
    exact (h.mono m).packH_positive (l.mono m)
      (fun t ht => (ph t ht).1) (fun t ht => (ph t ht).2)
  · rintro ⟨t, y⟩ ht q a
    change Price (q - 120) ((s t).packH x[t] (w t) y)
    by_cases nz : (s t).packH x[t] (w t) = 0
    · rw [nz]
      exact Price.zero
    obtain ⟨_, _, _, g⟩ := h.stop _ ht
    obtain ⟨_, _, hp, hu⟩ := g.packH_shot nz
    have b := (g.walls.tunedH g.panorama hp hu).price_render
      ((g.pair_ampH (w t)).cut_mono (Venue.pw_mono g.panorama.ge _)).web
      (g.skin.price_ampH _ a)
    exact (b y).mono (by linarith [(g.bounds g.panorama (w t)).2.2])

variable [BowlTheory] [MoldTheory]

open Classical in
theorem waves_point (wi : ∀ t ∈ U, IntWord (w t))
    {a : P → Sp} (la : LiftsOn a U) :
    LiftsOn (fun t => (s t).waves x[t] (w t) (a t)) U := by
  simp only [Seat.waves, Pi.add_apply, Finset.sum_apply]
  have v := (h.packH l wi).comp (.pair .id la) fun _ ht => ht
  refine LiftsOn.add v ?_
  apply LiftsOn.sum
  intro i _
  apply (Check.both l wi i).on
  · have b := (h.pack i).comp (.pair .id la) fun _ ht => ht
    exact (b.mono (fun _ ht => ht.1)).congr fun t ht => by rw [← ht.2, Pi.single_eq_same]
  · intro t ht n
    rw [Pi.single_eq_of_ne (Ne.symm n)]
    rfl

omit l

theorem waves : Sheaf.Joint (fun t => (s t).waves x[t]) U :=
  have g := h.comp (Q := P × Word × Sp)
    (V := {t | t.1 ∈ U ∧ IntWord t.2.1}) (.fst .id) (fun _ ht => ht.1)
  g.waves_point (.fst (.snd .id)) (fun _ ht => ht.2) (.snd (.snd .id))

end Seat.Hall

theorem Venue.Shape.port_joint {v : Venue} {z} (h : v.Shape z) :
    Vars.Joint (fun _ => z) U where
  m i j := ((h.m i).ribbon j).lifts.comp (.snd .id) fun _ _ => trivial
  f i j := ((h.f i).ribbon j).lifts.comp (.snd .id) fun _ _ => trivial
  u i j := ((h.u i).web j).lifts.comp (.snd .id) fun _ _ => trivial
  nu := .const _
  b := .const _
  geo := .const _
  harm j := (h.lifts j).comp (.snd .id) fun _ ht => ht.2

namespace Seat.Stop

variable {s : Seat} {primary r sat p z} (g : s.Stop primary r sat p z)
include g

theorem hall : Hall U (fun _ => s) primary (fun _ => z) where
  stop _ _ := ⟨_, _, _, g⟩
  seat := by
    have b : Lifts s.W := g.field.reg.lifts.mono (subset_kThick ..)
    exact ⟨⟨.const _, .const _, .const _, .const _, .const _, .const _, .const _,
      b.comp (.snd .id) (fun _ _ => trivial), .const _⟩, g.shape.port_joint⟩
  disp := g.visit.toShape.port_joint

variable [KIPTheory] [WallTheory] [Kinematics] [PayloadTheory]
variable [GenericTheory] [IntegrationTheory] [BowlTheory] [MoldTheory]

theorem waves_lifts : Sheaf.Lifts (s.waves (s.atZ z)) :=
  (g.hall (U := {t : Word × Sp | IntWord t.1})).waves_point
    (.fst .id) (fun _ ht => ht) (.snd .id)

end Seat.Stop
end

/-!
## Size controls at seat visits

Reflecting proof. Buffer conditions, size and liftability of
constraint rows and physical gradient.
-/

section
open ZoomCalc

open Pack
open scoped Matrix

section
variable [Zoom] [KGeom]

theorem port_rotate (q : KS3) : Price 0 q.rotate := by
  intro i j
  let n : KS2 := ⟨Pi.single j 1, by simp⟩
  simpa [KS2.rotate, n] using (exactPrice_ksph_val (KS2.rotate q n)).price i

theorem port_rotate_even {r W} (g : EvenZ r W) (hr : 0 ≤ r) (q : KS3) :
    EvenZ r (W ∘ KS2.rotate q) where
  even n := by
    have e : KS2.rotate q (-n) = -KS2.rotate q n := Subtype.ext (Matrix.mulVec_neg n.1 q.rotate)
    rw [Function.comp_apply, e, g.even]; rfl
  reg := by
    have f : TightZ (fun n : KS2 => (q, n)) := .pair (.const q) .id
    have b := tightZ_ks2_rotate.comp_univ f
    change TightZ (KS2.rotate q) at b
    have a := g.reg.pre b hr (fun _ _ => trivial)
    exact a

end

variable [Request] [Design] [Block] [Loom]

theorem clr_one_ne_zero : (1:Clr) ≠ 0 := by
  intro e
  have a := congrArg Fin.val e
  have h : 1 < Loom.nclr := lt_of_lt_of_le (by decide) Loom.nclr_ge
  apply h.ne'
  simpa [Fin.val_one'] using a

omit [Loom] in
theorem two_exact : ExactPrice 0 (2:K) := by
  simpa only [map_ofNat] using ExactPrice.real (by norm_num : (2:ℝ) ≠ 0)

namespace Stem

variable (a : Stem)

theorem rod_eq (g) : a.rod g = ∑ i, ∑ k, g i k • a.geoCol i k := by
  simp [rod, cols]

end Stem

/-- Constraint slots. -/
def slots (u : Word) (g : GeoVec) (b : K) : Vars :=
  { (0 : Vars) with nu := u, geo := g, b := b }

theorem slots_fit {u g b} {v : Venue}
    (hu : ∀ i, ¬v.board.Active i → u i = 0)
    (hg : ∀ i, ¬v.board.Pin i → g i = 0) :
    v.Fit (slots u g b) :=
  { (Venue.Fit.zero (v := v)) with
    off hi := ⟨rfl, rfl, rfl, hu _ hi⟩
    geo hi := hg _ hi }

theorem slots_price {u g b p} (hu : Price p u) (hg : Price p g) (hb : Price p b) :
    Price p (slots u g b) :=
  ⟨Price.zero, Price.zero, Price.zero, hu, hb, hg, Price.zero⟩

theorem slots_arc {u g b} (hu : Arc u) (hg : Arc g) (hb : Arc b) :
    Arc (fun t => slots (u t) (g t) (b t)) :=
  ⟨.const _, .const _, .const _, hu, hb, hg, .const _⟩

theorem slots_joint {P R : Type} [Reps P R] {U : Set P}
    {u g b} (hu : LiftsOn u U) (hg : LiftsOn g U) (hb : LiftsOn b U) :
    Vars.Joint (fun t => slots (u t) (g t) (b t)) U :=
  { Vars.Joint.zero with nu := hu, b := hb, geo := hg }

namespace Seat

theorem form_active (s : Seat) (primary lam x) :
    (s.form primary lam x).Active = s.Active := by cases primary <;> rfl

theorem form_pin (s : Seat) (primary lam x) :
    (s.form primary lam x).Pin = s.Pin := by cases primary <;> rfl

theorem form_raw [Through] (s : Seat) (primary lam x) :
    s.raw lam x = (s.bud lam x).G + (s.form primary lam x).rod (s.knobs x) := by
  cases primary <;> rfl

theorem control₀ [Through] (s : Seat) (primary lock lam x) :
    s.control lock lam x =
      slots ((s.form primary lam x).ears - s.base.energy)
        (fun i => (waveMass (s.pack x i) / s.ell) • (s.form primary lam x).pins i)
        (x.b - (if lock then (s.bud lam x).readB else s.base.b)) := by
  cases primary <;> rfl

variable {s : Seat} {primary : Bool} {r sat p q : ℝ} {z : Vars} {lam : K}

local notation "x" => s.atZ z
local notation "C" => s.roof primary x

local notation "A" => s.form primary lam x
local notation "Op" => s.Opening primary r sat p z

section
variable (s primary r sat p z lam)

/-- Bundle of size and width information at a seat visit. -/
structure Ledger : Prop extends Stop s primary r sat p z where
  permit : s.Permit sat p lam
  view : s.View primary r sat p x
  buffer {q : ℝ} : Op q → (A).Buffer primary q
  coarse : Price (-10) x
  form : Price (-120) A
  base_energy_price : Price 0 s.base.energy
  harmonic : ∃ t > (0:ℝ), ∀ w, Harm w → Price t (waveMass (s.waves x w))

end

namespace Stop

variable (h : s.Stop primary r sat p z)
include h

theorem base_energy_off {i} (hi : ¬s.Active i) : s.base.energy i = 0 := by
  simpa only [port_atZ_zero] using h.nil.energy_off hi

theorem rough_price [PayloadTheory] : Price (-10) x := by
  have g := h.rough.1.add (h.visit.small.price.mono
    (show -10 ≤ 10^8 * (auxTop-r) by linarith [h.top_r]))
  exact ⟨g.1, g.2.1, h.skin.u_price.mono (by norm_num), g.2.2.2⟩

private theorem coarse_freq {y : Vars} (hy : Price (-10) y) :
    Price (-120) (s.can y).f :=
  fun i ψ => ((((hy.2.1 i 0 ψ).add (hy.2.1 i 1 ψ)).div two_exact.low).div
    (h.ell.pow 2).low).mono (by push_cast; linarith [h.top_r, port_top])

variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory]
variable [Kinematics] [TubeTheory] [RibbonTheory] [LinChangeTheory]

theorem price_form (k : s.Permit sat p lam) : Price (-120) A := by
  have b : Price (-120) (s.bud lam x) := by
    refine Bud.price_iff.mpr ⟨k.1.price.mono (by norm_num),
      h.rough_price.2.2.2.2.1.mono (by norm_num),
      ((port_rotate _).mulVec h.rough.2.2).mono (by norm_num),
      fun _ => (h.rough.2.1 _).mono (by norm_num),
      ((h.ell.pow 2).inv.price.smul h.rough_price.2.2.2.1).mono ?_,
      fun w => (h.wave_stamp h.panorama w).2.2⟩
    push_cast; linarith [h.top_r, port_top]
  have l : (-120:ℝ) ≤ 0 := by norm_num
  have price := h.price.mono l
  cases primary
  · exact ⟨b, (exactPrice_ksph_val _).price.mono l, price.1, price.2.1,
      fun i => (price.2.2 i).abs, h.coarse_freq h.rough_price⟩
  · exact ⟨b, (exactPrice_ksph_val _).price.mono l, price.1, price.2.1,
      fun i => (price.2.2 i).abs, h.coarse_freq h.rough.1⟩

variable [MoldTheory] [KIPTheory] [GenericTheory] [IntegrationTheory] [MomentTheory]

theorem buffer (k : s.Permit sat p lam) (g : Op q) : (A).Buffer primary q where
  deck := h.view.deck.up (h.aperture.trans g.ge) g.le
  fits := {
    lam := by
      change (C).Mobile q lam
      intro nz
      rw [roof_flag, h.view.fits]
      exact ⟨(k.2 nz).1, h.aperture.trans g.ge, fun _ => (k.2 nz).2.trans g.ge⟩
    W := (port_rotate_even h.field (by linarith [h.floor]) _).weaken
      (h.aperture.trans g.ge)
    X := h.waves_fits g h.waves_lifts
  }
  price := (h.price_form k).mono (by price [])
  mass := by
    rw [form_active]
    intro i hi
    change ExactPrice _ (waveMass (s.waves x (Stem.car i)))
    rw [h.waves_car]
    exact (h.pack_mass hi).2
  pin := by rw [form_pin]; exact h.pin_one

theorem ledger (k : s.Permit sat p lam) : s.Ledger primary r sat p z lam :=
  ⟨h, k, h.view, h.buffer k, h.rough_price, h.price_form k, by
    intro i
    by_cases hi : s.Active i
    · simpa only [port_atZ_zero] using (h.nil.energy hi).2.price
    rw [h.base_energy_off hi]
    exact Price.zero, h.mass_harm⟩

end Stop

namespace Ledger

variable (h : s.Ledger primary r sat p z lam)
include h

theorem fits (g : Op q) : (s.bud lam x).Fits C false q :=
  (h.buffer g).fits

theorem air : (s.bud lam x).Air :=
  ⟨_, _, _, _, (h.buffer h.toStop.panorama).deck, Bool.false_le _, h.fits h.toStop.panorama⟩

theorem wave (i) : (A).wave i = s.pack x i := h.view.waves_car i

theorem budget (i) : 0 ≤ waveMass (s.pack x i) ∧ Price 0 (waveMass (s.pack x i)) := by
  by_cases hi : s.Active i
  · exact ⟨(h.view.mass_pack hi).1.le, (h.view.mass_pack hi).2.price⟩
  rw [h.toStop.pack_off hi, quiet_mass]
  exact ⟨le_rfl, Price.zero⟩

theorem weight (i) : Price (-2) (waveMass (s.pack x i) / s.ell) :=
  ((h.budget i).2.div h.ell.low).mono (by linarith [h.toStop.top_r, port_top])

theorem knobs : Price (-2) (s.knobs x) := by
  intro i
  rw [Seat.knobs]
  have v : Price 0 (x).geo := by
    change Price 0 (s.base.geo + z.geo)
    rw [h.geo, zero_add]
    exact h.visit.small.price.2.2.2.2.2.1.mono
      (by change 0 ≤ 10^8*(auxTop-r); linarith [h.toStop.top_r])
  exact ((h.weight i).smul (v i)).mono (by norm_num)

variable [Through] [BarTheory]

theorem sigma : 0 < (s.bud lam x).σ ∧ ExactPrice 0 (s.bud lam x).σ := by
  obtain ⟨_, ht, g⟩ := h.harmonic
  have d := (BarTheory.mass h.air h.permit.1.price g).high ht
  suffices 0 < (∑ i, (if i = (0:Clr) then lam else 1) * waveMass (s.waves x (Stem.car i))) ∧
      ExactPrice 0 (∑ i, (if i = (0:Clr) then lam else 1) * waveMass (s.waves x (Stem.car i))) by
    change High 0 (_ - ∑ i, (if i = (0:Clr) then lam else 1) *
      waveMass (s.waves x (Stem.car i))) at d
    simpa only [add_sub_cancel] using pos_exact_add this d
  simp only [h.view.waves_car]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ 0),
    Finset.sum_congr rfl (g := fun i => waveMass (s.pack x i))
      (fun _ hi => by rw [ite_eq_right (Finset.mem_erase.mp hi).1, one_mul]), ite_eq_left rfl]
  refine pos_exact_add
    (pos_exact_of_le (h.view.mass_pack h.pin_one.1)
      (Finset.single_le_sum (fun i _ => (h.budget i).1)
        (Finset.mem_erase.mpr ⟨clr_one_ne_zero, Finset.mem_univ _⟩))
      (Price.sum fun i _ => (h.budget i).2)) ?_
  simpa only [add_zero] using h.permit.1.mul_price (h.budget 0).2

theorem rack : (A).Rack 1.1 := BarTheory.rack (h.buffer h.toStop.panorama)

theorem virial_ratio : (A).virial / (A).σ = (x).b - (s.bud lam x).readB := by
  rw [h.rack.level, sub_div, mul_div_cancel_left₀ _ (show (A).σ ≠ 0 from h.sigma.2.ne_zero)]
  rfl

theorem control (lock) :
    s.control lock lam x =
      slots ((A).ears - s.base.energy)
        (fun i => (waveMass (s.pack x i) / s.ell) • (A).pins i)
        (if lock then (A).virial / (A).σ else (x).b - s.base.b) := by
  rw [s.control₀ primary, h.virial_ratio]
  split <;> rfl

theorem control_fit (lock) :
    (s.venue r sat q).Fit (s.control lock lam x) := by
  rw [h.control]
  refine slots_fit (fun i hi => ?_) (fun i hi => ?_)
  · rw [Pi.sub_apply, h.rack.ear (by rw [form_active]; exact hi),
      h.toStop.base_energy_off hi, sub_self]
  · have e : ¬(A).Pin i := by rw [form_pin]; exact hi
    rw [show (A).pins i = 0 from funext fun _ => by rw [Stem.pins, ite_eq_right e]; rfl, smul_zero]

theorem control_price (lock) :
    Price (-(c 26 : ℝ) - 2) (s.control lock lam x) := by
  rw [h.control]
  have p := h.rack.price
  apply slots_price
  · exact (p.1.mono (by price [])).sub (h.base_energy_price.mono (by price []))
  · exact fun i => ((h.weight i).smul (p.2.1 i)).mono (by price [])
  · split
    · exact (p.2.2.2.div h.sigma.2.low).mono (by price [])
    · exact (h.coarse.2.2.2.2.1.sub h.rough.1.2.2.2.2.1).mono (by price [])

variable [CellarTheory]

theorem raw_fit [FitKit.Core] (g : Op q) : Sheaf.Fits C false q (s.raw lam x) := by
  rw [s.form_raw primary]
  have b := h.buffer g
  exact ((CellarTheory.sky b.deck (Bool.false_le _)).G b.fits).add ((BarTheory.rack b).rod _)

theorem raw_price : Price (-(c 26 : ℝ) - 2) (s.raw lam x) := by
  rw [s.form_raw primary, Stem.rod_eq]
  refine (((CellarTheory.solo h.air).price h.form.1 (by norm_num)).1.mono
    (by price [])).add ?_
  exact Price.sum fun i _ => Price.sum fun j _ =>
    ((h.knobs i j).smul (h.rack.price.2.2.1 i j)).mono (by price [])

end Ledger
end Seat

variable {P R : Type} [Reps P R] {U : Set P}

theorem joint_rod {a : P → Stem} (h : ∀ i j, Sheaf.Joint (fun t => (a t).geoCol i j) U)
    {g} (l : LiftsOn g U) : Sheaf.Joint (fun t => (a t).rod (g t)) U := by
  simp only [Stem.rod_eq]
  zmove [h, l]; zside

variable [GenericTheory] [IntegrationTheory]

theorem Vars.Joint.energy {x} (h : Joint x U) : LiftsOn (fun t => (x t).energy) U :=
  .pi fun i => .sum fun j _ => LiftsOn.integralZ_finite ((h.m i j).mono fun _ ht => ht.1)

namespace Seat.Hall

variable {s : P → Seat} {primary : Bool} {z : P → Vars} (h : Hall U s primary z)
variable {lam : P → K} (l : LiftsOn lam U)
include h l

local notation "x[" t "]" => Seat.atZ (s t) (z t)
local notation "A[" t "]" => Seat.form (s t) primary (lam t) x[t]

variable [KGeom] [WallTheory] [PayloadTheory] [BowlTheory] [MoldTheory]
variable [KIPTheory] [Kinematics]

theorem bud : Bud.Joint (fun t => (s t).bud (lam t) x[t]) U := by
  refine ⟨l, h.actual.b, ?_, ?_, ?_, h.waves⟩
  · exact (h.seat.menu.frm.post tightZ_ks3_rotate.lifts_univ).mulVec h.seat.menu.w
  · dsimp only [Seat.bud, Function.comp_apply]
    have g := h.seat.menu.frm.post tightZ_ks3_inv.lifts_univ
    zmove [h.seat.menu.W, g, tightZ_ks2_rotate.lifts_univ] <;> zside
  · refine LiftsOn.smul ((h.seat.menu.ell.pow _).inv ?_) h.actual.nu
    intro t ht
    obtain ⟨_, _, _, g⟩ := h.stop _ ht
    exact pow_ne_zero _ g.ell_pos.ne'

theorem form : Stem.Joint (fun t => A[t]) U := by
  cases primary
  · exact ⟨h.bud l, h.seat.menu.frm, h.seat.menu.flag, h.seat.menu.τ,
      .pi (fun i => (h.seat.menu.β.apply i).abs), .pi (h.freq_can h.actual)⟩
  · exact ⟨h.bud l, h.seat.menu.frm, h.seat.menu.flag, h.seat.menu.τ,
      .pi (fun i => (h.seat.menu.β.apply i).abs), .pi (h.freq_can h.seat.base)⟩

variable [Through] [BarTheory] [CellarTheory]

theorem innards (b : ∀ t ∈ U, ∃ r sat p,
    (s t).Ledger primary r sat p (z t) (lam t)) :
    LiftsOn (fun t => (s t).knobs x[t]) U ∧
    Sheaf.Joint (fun t => (s t).raw (lam t) x[t]) U ∧
    ∀ lock, Vars.Joint (fun t => (s t).control lock (lam t) x[t]) U := by
  choose r sat p g using b
  obtain ⟨k, j⟩ := BarTheory.joint
    (fun t ht => ⟨_, _, (g t ht).buffer (g t ht).toStop.panorama⟩) (h.form l)
  have w i : LiftsOn (fun t => waveMass ((s t).pack x[t] i) / (s t).ell) U :=
    ((k.snd.snd.snd.snd.apply i).congr (fun _ ht => congrArg waveMass ((g _ ht).wave i))).div
      h.seat.menu.ell (fun _ ht => (g _ ht).ell_pos.ne')
  have knob : LiftsOn (fun t => (s t).knobs x[t]) U :=
    .pi fun i => (w i).smul (h.actual.geo.apply i)
  refine ⟨knob, ?_, fun lock => ?_⟩
  · simp only [form_raw _ primary]
    have G := (CellarTheory.joint (fun _ ht => (g _ ht).air)
      (h.bud l) (fun _ ht => (g _ ht).form.1)).1
    exact G.addJ (joint_rod j knob)
  · have v : LiftsOn (fun t =>
        if lock then (A[t]).virial / (A[t]).σ else (x[t]).b - (s t).base.b) U := by
      split_ifs
      · exact k.snd.snd.fst.div k.snd.snd.snd.fst fun _ ht => (g _ ht).sigma.2.ne_zero
      · exact h.actual.b.sub h.seat.base.b
    have f := slots_joint (k.fst.sub h.seat.base.energy)
      (.pi fun i => (w i).smul (k.snd.fst.apply i)) v
    exact f.congr fun _ ht => ((g _ ht).control lock).symm

end Seat.Hall
end

/-!
## Arc course, packets and geometry

Reflecting proof. Analytic families with moving envelopes and
slowly moving canopies.
-/

section
open ZoomCalc

open Pack
open scoped Matrix

section
variable [Zoom]

theorem cut_widen {u : Pattern KC} {p q r e}
    (h : CutWeb p r e u) (l : p ≤ q) : CutWeb q r e u :=
  h.mono l (by linarith) (by linarith)

namespace Drift
variable {a b : K → K} {p q : ℝ}

theorem mono (h : Drift p a) (l : q ≤ p) : Drift q a where
  arc := h.arc
  osc _ ht := (h.osc _ ht).mono l

theorem mul (h : Drift p a) (g : Drift p b) (ha : Price q (a 0)) (gb : Price q (b 0))
    (le : q ≤ p) :
    Drift (p + q) (fun t => a t * b t) where
  arc := h.arc.mul g.arc
  osc t ht := by
    rw [show a t * b t - a 0 * b 0 = (a t-a 0)*b t + (b t-b 0)*a 0 by ring]
    have pb : Price q (b t) := by
      simpa only [add_sub_cancel] using gb.add ((g.osc _ ht).price.mono le)
    exact ((h.osc _ ht).mul_price pb).add ((g.osc _ ht).mul_price ha)

theorem inv [ArcTheory] (h : Drift p a) (e : ∀ t ∈ delta, ExactPrice q (a t)) :
    Drift (p-2*q) (fun t => (a t)⁻¹) where
  arc := h.arc.inv (fun _ ht => (e _ ht).price) (e _ zero_mem_delta).low
  osc t ht := by
    rw [inv_sub_inv (e t ht).ne_zero (e _ zero_mem_delta).ne_zero, div_eq_mul_inv]
    exact ((h.osc _ ht).sub_symm.mul_price
      ((e _ ht).mul (e _ zero_mem_delta)).inv.price).mono (by linarith)

end Drift

/-- A pair of tuned arcs. -/
def Sling (row : K → RayRow) (p r e : ℝ) (ℓ : K → K)
    (L : K → Line) (g : K → Chirps) : Prop :=
  ∀ j, TuneArc row p r e ℓ L (fun t => g t j)

namespace Sling

variable [Kinematics] {row : K → RayRow} {p r e : ℝ} {ℓ : K → K}
    {L : K → Line} {g : K → Chirps} (h : Sling row p r e ℓ L g)
include h

theorem render {u : K → Sheets} (w : ∀ t ∈ delta, ∀ j, CutWeb p r e (u t j))
    (a : Arc u) :
    Arc (fun t => (L t).render (ℓ t) (g t) (u t)) := by
  intro x k
  simp only [Line.render, Finset.sum_apply]
  exact Arc.sum (fun j _ => Kinematics.arc_packOne (h j) j (fun _ ht => w _ ht j) (a j) x k)

theorem recover {u : K → Rad} (w : ∀ t ∈ delta, Tube p (row t) (u t))
    (a : Arc u) :
    Arc (fun t => (L t).recover (ℓ t) (g t) (u t)) :=
  fun j => Kinematics.arc_unpackOne (h j) j w a

end Sling
end

namespace Seat

variable [Request] [Design] [Block] [Loom]

theorem roof_frm (s : Seat) (primary x) : (s.roof primary x).frm = s.frm := by
  cases primary <;> rfl

theorem roof_τ (s : Seat) (primary x) : (s.roof primary x).τ = s.τ := by
  cases primary <;> rfl

theorem roof_b (s : Seat) (primary x) : (s.roof primary x).b = fun i => |s.β i| := by
  cases primary <;> rfl

theorem rod_arc {a : K → Stem} (h : Arc (fun t => (a t).geoCol)) {g} (k : Arc g) :
    Arc (fun t => (a t).rod (g t)) := by
  intro w n j
  simp only [Stem.rod_eq, Finset.sum_apply, Pi.smul_apply]
  exact Arc.sum (fun i _ => Arc.sum fun m _ => (k i m).smul (h i m w n j))

structure Course (s : K → Seat) (primary : Bool) (r sat p : ℝ)
    (z : K → Vars) (lam : K → K) : Prop where
  log (t) : t ∈ delta → (s t).Ledger primary r sat p (z t) (lam t)
  seat : Arc s
  disp : Arc z
  level : Arc lam
  radius (i) : Arc (fun t => |(s t).β i|)
  tiny : ∀ t ∈ delta, Price 300 ((s t).motion (z t) - (s 0).motion (z 0))

namespace Course

variable {s : K → Seat} {primary : Bool} {r sat p : ℝ} {z : K → Vars} {lam : K → K}
    (h : Course s primary r sat p z lam)
include h

local notation "x[" t "]" => Seat.atZ (s t) (z t)
local notation "A[" t "]" => Seat.form (s t) primary (lam t) x[t]
local notation "C[" t "]" => Seat.roof (s t) primary x[t]
local notation "v" => Seat.venue (s 0) r sat 1.1

theorem stop (t) (ht : t ∈ delta) : (s t).Stop primary r sat p (z t) :=
  (h.log t ht).toStop

theorem here : (s 0).Stop primary r sat p (z 0) := h.stop 0 zero_mem_delta

theorem ell : Drift 290 (fun t => (s t).ell) :=
  ⟨h.seat.1.1, fun _ ht => ((h.tiny _ ht).1).high (by norm_num)⟩

theorem time (i) : Drift 290 (fun t => (s t).τ i) :=
  ⟨h.seat.1.2.2.2.1 i, fun _ ht => ((h.tiny _ ht).2.2.1 i).high (by norm_num)⟩

theorem frm : Arc (fun t => (s t).frm) := h.seat.1.2.1

theorem sway : Sway s primary r sat p 290 z where
  cost := by linarith [h.here.floor, port_top]
  payload _ ht := (h.stop _ ht).payload
  base := h.seat.2
  flag := h.seat.1.2.2.1
  sign := h.seat.1.2.2.2.2.2.1
  arcZ := h.disp
  beta i := ⟨h.seat.1.2.2.2.2.1 i, fun _ ht => ((h.tiny _ ht).2.2.2.1 i).high (by norm_num)⟩
  chi i := ⟨h.seat.1.2.2.2.2.2.2.2.2 i,
    fun _ ht => ((h.tiny _ ht).2.2.2.2.1 i).high (by norm_num)⟩
  base_f i j ψ := ⟨h.seat.2.2.1 i j ψ,
    fun _ ht => ((h.tiny _ ht).2.2.2.2.2.1 i j ψ).high (by norm_num)⟩
  extra_f i j ψ := ⟨h.disp.2.1 i j ψ,
    fun _ ht => ((h.tiny _ ht).2.2.2.2.2.2 i j ψ).high (by norm_num)⟩

private theorem rig {row : K → RayRow} {q e : ℝ} (u : q ≤ 1.1)
    {τ β : K → K} {g : K → Chirps}
    (d : Drift 290 τ) (b : Drift 290 β)
    (f : ∀ j ψ, Drift 250 (fun t => g t j ψ))
    (w : ∀ t ∈ delta,
      TunedPair (row t) q r e (s t).ell ⟨(s t).frm, τ t, β t⟩ (g t)) :
    Sling row q r e (fun t => (s t).ell) (fun t => ⟨(s t).frm, τ t, β t⟩) g := by
  have l : 100*(q+|r|) < 250 := by
    rw [abs_of_nonneg (by linarith [h.here.floor])]
    linarith [h.here.top_r, port_top]
  have v' : 100*(q+|r|) ≤ 290 := by linarith
  intro j
  exact {
    tuned t ht := w t ht j
    arcℓ := h.ell.arc
    arcL := ⟨h.frm, d.arc, b.arc⟩
    arcg := fun ψ => (f j ψ).arc
    step t ht := ((h.ell.osc _ ht).mono v').pair <|
      (((h.tiny _ ht).2.1).high (by linarith)).pair <| ((d.osc _ ht).mono v').pair <|
        ((b.osc _ ht).mono v').pair ⟨_, l, fun ψ => ((f j ψ).osc t ht).price⟩
  }

theorem g (i j ψ) : Drift 250 (fun t => (s t).g x[t] i j ψ) := by
  have a := (h.log 0 zero_mem_delta).coarse.2.1 i j ψ
  exact ((h.sway.beta i).mul (h.sway.f i j ψ) (q := -10)
    ((h.here.price.2.2 i).mono (by norm_num)) a (by norm_num)).mono (by norm_num)

theorem energy [IntegrationTheory] [GenericTheory] :
    Arc (fun t => (s t).base.energy) := by
  intro i
  unfold Vars.energy
  exact Arc.sum (fun j _ => arc_integralZ_finite (fun ψ _ => h.seat.2.1 i j ψ)
    (fun _ ht => (((h.stop _ ht).shape.m i).ribbon j).lifts.restrict _))

variable [ArcTheory]
variable {i : Clr} {w : Word}

theorem active (hi : (s 0).Active i) (t) (ht : t ∈ delta) : (s t).Active i :=
  (h.sway.active ht i).mpr hi

section
variable [WallTheory]

theorem sling (hi : (s 0).Active i) :
    Sling (fun t => (C[t]).row false (Stem.car i)) ((v).pc i) r ((v).ec i)
      (fun t => (s t).ell) (fun t => (s t).line i) (fun t => (s t).g x[t] i) :=
  h.rig (h.here.bounds h.here.panorama _).2.2 (h.time i) (h.sway.beta i)
    (h.g i) (fun t ht => (h.stop t ht).walls.tuned (h.stop t ht).panorama (h.active hi t ht))

theorem pure (hp : (s 0).board.Positive w) (hu : (s 0).board.Pure w)
    (t) (ht : t ∈ delta) :
    (s t).board.Positive w ∧ (s t).board.Pure w :=
  h.sway.persist zero_mem_delta ht hp hu

theorem slingH (hp : (s 0).board.Positive w) (hu : (s 0).board.Pure w) :
    Sling (fun t => (C[t]).row false w) ((v).pw w) r ((v).ew w)
      (fun t => (s t).ell) (fun t => (s t).lineH w) (fun t => (s t).gH x[t] w) := by
  obtain ⟨_, m, u⟩ := h.here.bounds h.here.panorama w
  refine h.rig u (drift_avg h.time w) (h.sway.betaH w) ?_ (fun t ht =>
    let k := h.pure hp hu t ht
    (h.stop t ht).walls.tunedH (h.stop t ht).panorama k.1 k.2)
  intro j ψ
  have b := (h.here.walls.staves h.here.panorama.ge le_rfl).harmonics hp hu
  exact ((h.sway.betaH w).mul (h.sway.fH hp.1.1 ψ) (q := -10)
    (b.beta.price.mono (by norm_num)) ((b.freq ψ).2.price.mono (by
      change -10 ≤ 2*r-2*((((s 0).venue r sat p).reset 1.1).ew w)
      linarith [h.here.floor])) (by norm_num)).mono (by norm_num)

variable [ElemTheory] [MoldTheory]

theorem actual : Arc (fun t => x[t]) := h.sway.actual

theorem amp : Arc (fun t => (s t).amp x[t]) :=
  fun i j ψ => (h.sway.effects i j ψ).2.2

theorem tint : Arc (fun t => (s t).tint x[t]) :=
  fun i j ψ => (h.sway.effects i j ψ).2.1

variable [Kinematics]

theorem pack : Arc (fun t => (s t).pack x[t]) := by
  intro i
  by_cases hi : (s 0).Active i
  · unfold Seat.pack
    refine (h.sling hi).render ?_ (h.amp i)
    intro t ht j
    let m := (s t).venue r sat p
    have l := Venue.pc_mono («v» := m) (h.stop t ht).panorama.ge i
    exact cut_widen ((h.log t ht).view.amp i j) l
  · exact (Arc.const 0).congr fun t ht =>
      ((h.stop t ht).pack_off (mt (h.sway.active ht i).mp hi)).symm

variable [BowlTheory]

theorem waves : Arc (fun t => (s t).waves x[t]) := by
  intro w
  by_cases e : (s 0).board.Positive w ∧ (s 0).board.Pure w
  · rcases port_words w with hw|⟨i, rfl⟩
    · simp only [waves_other _ _ hw, Menu.packH]
      refine (h.slingH e.1 e.2).render ?_ (h.sway.ampH w)
      intro t ht j
      let m := (s t).venue r sat p
      have l := Venue.pw_mono («v» := m) (h.stop t ht).panorama.ge w
      exact cut_widen ((h.log t ht).view.ampH w j) l
    · exact (h.pack i).congr fun t ht => ((h.log t ht).view.waves_car i).symm
  · refine (Arc.const 0).congr fun t ht => Eq.symm (not_not.mp fun nz => e ?_)
    have g := h.log t ht
    exact h.sway.persist ht zero_mem_delta
      ((g.view.positive _).mp ((g.fits (h.stop t ht).panorama).X.shot nz)) (g.view.pure nz)

end

theorem recip2 : Drift 270 (fun t => ((s t).ell ^ 2)⁻¹) := by
  have l := h.here.floor
  have u := h.here.top_r.trans port_top
  have g : Drift (290+r) (fun t => (s t).ell^2) := by
    simp only [sq]
    exact h.ell.mul h.ell h.here.ell.price h.here.ell.price (by linarith)
  exact (g.inv (fun _ ht => (h.stop _ ht).ell.pow 2)).mono (by push_cast; linarith)

theorem freq (i ψ) : Drift 250 (fun t => (C[t]).f i ψ) := by
  have f {y : K → Vars} (d : ∀ j, Drift 290 (fun t => (y t).f i j ψ))
      (py : Price (-10) (y 0)) :
      Drift 250 (fun t => ((s t).can (y t)).f i ψ) := by
    dsimp only [Menu.can]
    simp only [div_eq_mul_inv _ (_ ^ _)]
    refine (Drift.mul (((d 0).add (d 1)).half.mono (by norm_num))
      h.recip2 (q := -20) ?_ ?_ (by norm_num)).mono (by norm_num)
    · exact (((py.2.1 i 0 ψ).add (py.2.1 i 1 ψ)).div two_exact.low).mono (by norm_num)
    · exact (h.here.ell.pow 2).inv.price.mono (by push_cast; linarith [h.here.top_r, port_top])
  cases primary
  · exact f (y := fun t => x[t]) (fun _ => h.sway.f ..) (h.log 0 zero_mem_delta).coarse
  · exact f (y := fun t => (s t).base) (fun _ => h.sway.base_f ..) h.here.rough.1

theorem match_zero (t) (ht : t ∈ delta) : (C[t]).Matched C[0] where
  flag := by rw [roof_flag, roof_flag]; exact h.sway.flag_eq ht zero_mem_delta
  frame := by rw [roof_frm, roof_frm]; exact (h.tiny _ ht).2.1.mono (by norm_num)
  time i _ := by rw [roof_τ, roof_τ]; exact ((h.time i).osc _ ht).price.mono (by norm_num)
  radius i _ := by
    rw [roof_b, roof_b]
    exact (((h.sway.beta i).osc _ ht).price.of_abs_le (abs_abs_sub_abs_le_abs_sub ..)).mono
      (by norm_num)
  freq i _ ψ := ((h.freq i ψ).osc _ ht).price.mono (by norm_num)

variable [KGeom]

theorem W : Arc (fun t => (A[t]).W) := by
  intro n
  change Arc (fun t => (s t).W (KS2.rotate (s t).frm⁻¹ n))
  apply arc_diag (fun t u => (s t).W (KS2.rotate (s u).frm⁻¹ n))
  · intro t ht
    have r₀ : 0 ≤ r := by linarith [h.here.floor]
    have b := tightZ_ks2_rotate.comp_univ (tightZ_ks3_inv.pair (.const n))
    have a := (h.stop _ ht).field.reg.pre b r₀ (fun _ _ => trivial)
    apply a.hol (s 0).frm trivial h.frm
    exact fun _ hu => (h.tiny _ hu).2.1.high (by linarith [h.here.top_r, port_top])
  · exact fun _ _ => h.seat.1.2.2.2.2.2.2.2.1 _

variable [WallTheory] [ElemTheory] [MoldTheory] [BowlTheory] [Kinematics]

theorem bud : Arc (fun t => (s t).bud (lam t) x[t]) := by
  refine ⟨h.level, h.actual.2.2.2.2.1, ?_, h.W, ?_, h.waves⟩
  · have a := tightZ_ks3_rotate.arc h.frm
    intro i
    change Arc (fun t => ∑ j, (s t).frm.rotate i j * (s t).w j)
    exact Arc.sum (fun j _ => (a i j).mul (h.seat.1.2.2.2.2.2.2.1 j))
  · exact fun i => h.recip2.arc.mul (h.actual.2.2.2.1 i)

theorem form : Arc (fun t => A[t]) := by
  have f (i ψ) := (h.freq i ψ).arc
  cases primary <;> exact ⟨h.bud, h.frm, h.sway.flag, fun i => (h.time i).arc,
    h.radius, f⟩

variable [Through] [BarTheory] [CellarTheory] [FitKit.Core] [GenericTheory] [IntegrationTheory]

theorem innards :
    Arc (fun t => (s t).knobs x[t]) ∧
    Arc (fun t => (s t).raw (lam t) x[t]) ∧
    ∀ lock, Arc (fun t => (s t).control lock (lam t) x[t]) := by
  have buf t ht := (h.log t ht).buffer (h.stop _ ht).panorama
  have b t ht := (buf t ht).deck.buffered (Bool.false_le _)
  have k t ht := (buf t ht).fits.transport (b t ht) (b 0 zero_mem_delta) (h.match_zero t ht)
  obtain ⟨ear, pins, col, vir, sig, m⟩ := BarTheory.arc (fun t ht => ⟨buf t ht, k t ht⟩) h.form
  have w i : Arc (fun t => waveMass ((s t).pack x[t] i) / (s t).ell) :=
    Arc.div ((m i).congr (fun t ht => congrArg waveMass ((h.log t ht).wave i)))
      h.ell.arc (fun _ ht => (h.stop _ ht).ell.price) h.here.ell.low
  have knob : Arc (fun t => (s t).knobs x[t]) :=
    fun i j => (w i).mul (h.actual.2.2.2.2.2.1 i j)
  refine ⟨knob, ?_, fun lock => ?_⟩
  · simp only [form_raw _ primary]
    have G := ((CellarTheory.sky (buf 0 zero_mem_delta).deck (Bool.false_le _)).arc
      k h.bud (fun t ht => (h.log t ht).form.1)).1
    exact fun i j y => (G i j y).add (rod_arc col knob i j y)
  · have lev : Arc (fun t =>
        if lock then (A[t]).virial / (A[t]).σ else (x[t]).b - (s t).base.b) := by
      split_ifs
      · exact vir.div sig (fun _ ht => (h.log _ ht).sigma.2.price)
          (h.log 0 zero_mem_delta).sigma.2.low
      · exact h.actual.2.2.2.2.1.sub h.seat.2.2.2.2.2.1
    refine (slots_arc (fun i => (ear i).sub (h.energy i))
      (fun i j => (w i).mul (pins i j)) lev).congr ?_
    exact fun t ht => ((h.log t ht).control lock).symm

end Course
end Seat
end

/-!
## Frequency test envelope

Reflecting proof. Size and analytic properties of the test varying
the carrier frequency. Here we only need coarse web bounds.
-/

open ZoomCalc

open Pack

variable [Request] [Design] [Block]

abbrev Coarse := Web (A := KC) 3 3 3

structure Gauge (q : ℝ) (f : K → K) (a : Pattern KC) : Prop where
  lo : -3 ≤ q
  hi : q ≤ 0
  ribbon : Ribbon 3 f
  coarse : Coarse a
  freq (ψ) : ExactPrice q (f ψ)
  norm (ψ) : ExactPrice (-q) (kip2 (a ψ) (a ψ)).re
  price : Price 0 a

def rudder (f : K → K) (a : Pattern KC) (ψ : K) (y : Y) : KC :=
  (2*f ψ)⁻¹ • difZ (a ψ) y y

def bal (f : K → K) (a : Pattern KC) (ψ : K) : K :=
  (kip2 (a ψ) (rudder f a ψ)).im / (kip2 (a ψ) (a ψ)).re

namespace Gauge

variable [ArcTheory] [RibbonTheory]
variable {q : ℝ} {f : K → K} {a : Pattern KC} (h : Gauge q f a)
include h

theorem rud : Coarse (rudder f a) := by

  have g := ((Ribbon.const 2).mul h.ribbon).inv_of_exact fun ψ => two_exact.mul (h.freq ψ)
  exact g.smul_web h.coarse.dilation

theorem coarse_test : Coarse (fun ψ => freqTest (f ψ) (a ψ)) :=
  h.coarse.freqTest h.ribbon h.freq h.norm

theorem price_rudder : Price (-6) (rudder f a) := by
  intro ψ y
  by_cases hz : rudder f a ψ y = 0
  · rw [hz]; exact Price.zero
  have l := h.rud.support ψ y hz
  exact ((two_exact.mul (h.freq ψ)).inv.price.smul
    (((h.coarse.band ψ).hol y).price_difZ_disc (fun _ _ => h.price ψ _) mem_disc_self l)).mono
      (by linarith [h.hi])

theorem price_bal : Price (-15) (bal f a) := by
  intro ψ
  have b := price_kip (h.coarse.band ψ) (h.rud.band ψ) (h.price ψ) (h.price_rudder ψ)
  exact (b.im.div (h.norm ψ).low).mono (by linarith [h.lo])

theorem price_test : Price (-15) (fun ψ => freqTest (f ψ) (a ψ)) := by
  intro ψ
  have k := Price.I.mul (h.price_bal ψ).ofK
  exact ((h.price_rudder ψ).mono (by norm_num)).sub ((k.smul (h.price ψ)).mono (by norm_num))

end Gauge

section
variable [KIPTheory] [ArcTheory] [RibbonTheory]

theorem arc_test {f : K → K → K} {a : K → Pattern KC} {q}
    (g : ∀ t ∈ delta, Gauge q (f t) (a t)) (hf : Arc f) (ha : Arc a) :
    Arc (fun t ψ => freqTest (f t ψ) (a t ψ)) := by
  intro ψ
  have r : Arc (fun t => rudder (f t) (a t) ψ) := by
    have n := ((Arc.const 2).mul (hf ψ)).inv (fun t ht =>
      (two_exact.mul ((g t ht).freq ψ)).price)
      (two_exact.mul ((g 0 zero_mem_delta).freq ψ)).low
    exact fun y => n.smul (RibbonTheory.arc_web_deriv_y (fun t ht => (g t ht).coarse)
      ha y ψ y)
  have l t ht := (g t ht).coarse.integrable_slice ψ
  have b : Arc (fun t => bal (f t) (a t) ψ) :=
    (arc_kip2 (ha ψ) r l (fun _ ht => (g _ ht).rud.integrable_slice ψ)).im.div
      (arc_kip2 (ha ψ) (ha ψ) l l).re
      (fun t ht => ((g t ht).norm ψ).price) ((g 0 zero_mem_delta).norm ψ).low
  exact fun y => (r y).sub (((Arc.const KC.I).mul b.ofK).smul' (ha ψ y))

theorem WallLet.test [TransferTheory] [FilterTheory] {P R : Type} [Reps P R] {U : Set P}
    {f : P → K → K} {a : P → Pattern KC}
    (ha : WallLet U a) (hf : LiftsOn (fun t : P × K => f t.1 t.2) {t | t.1 ∈ U})
    (w : ∀ t ∈ U, ∃ q, Gauge q (f t) (a t)) :
    WallLet U (fun t ψ => freqTest (f t ψ) (a t ψ)) := by
  choose q g using w
  have r : WallLet U (fun t => rudder (f t) (a t)) := by
    refine .web ?_ fun t ht => ⟨_, _, _, le_rfl, (g t ht).rud⟩
    refine LiftsOn.smul (LiftsOn.inv ((LiftsOn.const 2).mul ?_) ?_)
      (LiftsOn.difZ_family (r := 3) ?_ ?_ (.snd (.snd .id)) (.snd (.snd .id)))
    · zmove [hf]; zside
    · exact fun _ ht => (two_exact.mul ((g _ ht).freq _)).ne_zero
    · zmove [ha.lifts]; zside
    · exact fun _ ht => ((g _ ht).coarse.band _).hol _
  have b : LiftsOn (fun t : P × K => bal (f t.1) (a t.1) t.2) {t | t.1 ∈ U} :=
    (ha.kip r).im.div (ha.kip ha).re fun _ ht => ((g _ ht).norm _).ne_zero
  refine .web ?_ fun t ht => ⟨_, _, _, le_rfl, (g t ht).coarse_test⟩
  exact r.lifts.sub (((LiftsOn.const KC.I).mul
    ((b.comp (.pair (.fst .id) (.fst (.snd .id))) fun _ ht => ht).ofK)).smul ha.lifts)

end

namespace Seat.Stop
variable [Loom] {s : Seat} {primary r sat p z} (h : s.Stop primary r sat p z)
include h

local notation "x" => s.atZ z
local notation "v" => s.venue r sat p

theorem coarse_cut {q} (g : s.Opening primary r sat p z q) {w} {a}
    (m : CutWeb (((v).reset q).pw w) r ((v).ew w) a) :
    Coarse a := by
  obtain ⟨_, _, u⟩ := h.bounds g w
  have b := (h.payload.widths w).1
  exact m.mono (by linarith) (by linarith [h.floor]) (by linarith [h.floor])

theorem coarse_web {q} (g : s.Opening primary r sat p z q) {w} {a}
    (m : Web (((v).reset q).pw w) (((v).reset q).pw w - (v).ew w)
      (((v).reset q).pw w - (v).ew w) a) :
    Coarse a := by
  obtain ⟨_, _, u⟩ := h.bounds g w
  have b := (h.payload.widths w).1
  exact m.mono (by linarith) (by linarith [h.floor]) (by linarith [h.floor])

variable [PayloadTheory] [BowlTheory] [MoldTheory] {i : Clr}

theorem gauge (hi : s.Active i) (j) :
    Gauge (2*r-2*(v).ec i) ((x).f i j) (s.amp x i j) := by
  obtain ⟨l, m, u⟩ := h.payload.cwidths i
  have k := h.floor
  have v' := port_top
  refine {
    lo := by linarith
    hi := by linarith
    ribbon := ((h.skin.shape.f i).ribbon j).mono (by linarith)
    coarse := (h.skin.amp i j).mono (by linarith) (by linarith) (by linarith)
    freq ψ := (h.freq hi j ψ).2
    norm ψ := ?_
    price := h.skin.price_amp i j
  }
  have f := congrArg KC.re (h.amplitude_mass hi j ψ)
  rw [KC.smul_re, KC.smul_re, KC.one_re, mul_one] at f
  have g := (h.freq hi j ψ).2
  simpa only [← f, inv_mul_cancel_left₀ g.ne_zero, add_zero] using
    g.inv.mul (h.slice_mass hi j ψ).2

end Seat.Stop

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
