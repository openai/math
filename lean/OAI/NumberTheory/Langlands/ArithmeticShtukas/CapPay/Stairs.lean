module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Charter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Payroll.Agreement
public import OAI.NumberTheory.Langlands.ChargePull
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Absolute
import OAI.NumberTheory.Langlands.ArithmeticShtukas.SparkPlan
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteRename
import OAI.NumberTheory.Langlands.LatticeModifications.PaletteMore
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Recut

/-!
# Payroll descent along the plain campaign

Isolates the appointment/transport assumptions on `Gov` used in
payroll. The `ride` is the travel along the plain plan; it need only
be available at one tempo. We don't need coherent travel for any
other plan; it suffices for their incidence to agree with the ride.

`parallel` extends compatibility by connectedness.
`horizontal` converts local agreement at zero lag into global agreement.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPay

open LatticeModifications Supply Emission _root_.CategoryTheory

variable {F : Type} [Field F] [NumberField F]
variable {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]
variable {L : Ac.{0}} [Tensor L]
variable [Serre.Available.{0}]
variable {R : RGov g K L} {D : Depot L}

abbrev Pal (p : AbsPlan g K) (n : ℕ) (x : Palette g.clock mainU) :=
  x.Pal n (p.Color mainU)

abbrev Hall (R : RGov g K L) (D : Depot L) (x : Palette g.clock mainU) (i : R.Pad mainU) :=
  (R.hub D x.shape i).C

/-- Plain travel and qualification needed for payroll. -/
structure Stairs (D : Depot L) (R : RGov g K L) where
  seat {p : AbsPlan g K} {n x} : p.OK → Pal p n x → ∃ i, R.Salaried p n x i
  down {p n x i} : R.Salaried p n x i → R.PaidAt p.vista n x i
  trim {p n x i d f} : R.Salaried p n x i → Visit.one d f ∈ p.extra →
    R.Salaried (p.vista.cut d f) n x i
  tip {p q : AbsPlan g K} {n x i} : R.Salaried p n x i → p.Tip q → q.OK → Pal q n x → R.Salaried q n x i
  ride {v n x i y j} : R.PaidAt v n x i → R.PaidAt v n y j → (Hall R D x i ⟶ Hall R D y j)
  refl {v n x i} (e : R.PaidAt v n x i) : ride e e = 𝟙 _
  comp {v n x i y j z k} (e : R.PaidAt v n x i) (f : R.PaidAt v n y j)
      (g : R.PaidAt v n z k) :
    ride e f ≫ ride f g = ride e g
  inc {p n x i y j} (e : R.Salaried p n x i) (f : R.Salaried p n y j) (h : x ≤ y) :
    ride (down e) (down f) = R.absInc D p x y i j

variable {p : AbsPlan g K} {v : Vista g K} {d : Donor K} {l r : Fold g.d.Leg} {n : ℕ}
variable {x y z : Palette g.clock mainU} {i j k : R.Pad mainU}

namespace Stairs

variable (s : Stairs D R)

include s in
theorem constant {A : Sort*} (vote : ∀ {x i}, R.Salaried p n x i → A)
    (eq : ∀ {x i y j} (e : R.Salaried p n x i) (f : R.Salaried p n y j), x ≤ y → vote e = vote f)
    (e : R.Salaried p n x i) (f : R.Salaried p n y j) :
    vote e = vote f := by
  have pair {x y : Palette g.clock mainU} {i j}
      (e : R.Salaried p n x i) (f : R.Salaried p n y j) (h : Disjoint x.shape y.shape) :
      vote e = vote f := by
    obtain ⟨m, k⟩ := s.seat (x := x.patch y) e.ok (Ramp.Pal.patch e.pal f.pal)
    exact (eq e k Ramp.le_patch).trans (eq f k (Ramp.le_patch_right h)).symm
  obtain ⟨a, h⟩ := x.toRamp.rename_disjoint (x.shape ∪ y.shape)
  obtain ⟨m, k⟩ := s.seat (x := x.rename a) e.ok (Ramp.Pal.rename e.pal a)
  exact (pair k e (disjoint_sup_right.mp h).1).symm.trans (pair k f (disjoint_sup_right.mp h).2)

theorem via (e : R.Salaried p n x i) (f : R.Salaried p n y j) (h : x ≤ y)
    {q : (Hall R D y j).Obj → ℂ}
    (hq : IsCharge (C := (Hall R D y j).triCat) q)
    (a : R.PaidAt p.vista n z k) :
    (s.ride a (s.down f)).pull q = (s.ride a (s.down e)).pull ((R.absInc D p x y i j).pull q) := by
  rw [← s.comp a (s.down e), hq.pull_comp, s.inc e f h]

theorem parallel
    (q : ∀ x i, (Hall R D x i).Obj → ℂ)
    (ch : ∀ {x i}, R.Salaried p n x i → IsCharge (C := (Hall R D x i).triCat) (q x i))
    (ok : ∀ {x i y j}, R.Salaried p n x i → R.Salaried p n y j → x ≤ y →
      (R.absInc D p x y i j).pull (q y j) = q x i)
    (a : R.PaidAt p.vista n z k) (e : R.Salaried p n x i) (f : R.Salaried p n y j) :
    (s.ride a (s.down e)).pull (q x i) = (s.ride a (s.down f)).pull (q y j) := by
  refine s.constant (p := p) (n := n)
    (fun {x i} e => (s.ride a (s.down e)).pull (q x i)) ?_ e f
  intro x i y j e f h
  rw [s.via e f h (ch f), ok e f h]

variable {Ξ : Galaxy g K} {o : Payroll D R Ξ}

theorem pull_pay (law : o.Fair) (e : R.PaidAt v n x i) (f : R.PaidAt v n y j)
    (c d hd A) :
    (s.ride e f).pull (o.pay v c y j d hd A) = o.pay v c x i d hd A := by
  have h : (s.ride e e).pull (o.pay v c x i d hd A) = (s.ride e f).pull (o.pay v c y j d hd A) :=
    s.parallel (p := v.plain) (fun x i => o.pay v c x i d hd A)
      (fun a => law.charge a c d hd A) (fun a b g => law.inc a b g c d hd A) e e f
  rw [← h, s.refl, (law.charge e c d hd A).pull_id]

include s in
theorem horizontal (law : o.Fair) (fill : o.Filled) (hit : o.Coincides) : o.Horizontal := by
  intro v n x i e c d hd d' hd'
  have hv := e.ok.vista
  have red (d) (hd) : o.pay v c x i d hd (Ξ.orbit d hd).z =
      o.pay v c x i v.clear hv.good (Ξ.orbit v.clear hv.good).z := by
    by_cases h : d.p = v.clear.p
    · exact fill e c d hd h
    obtain ⟨y, j, f, eq⟩ := hit v d ⟨hv, hd, Ne.symm h⟩ n c
    have g : R.PaidAt v n y j := s.down f
    rw [← s.pull_pay law e g, eq, s.pull_pay law]
  exact (red d hd).trans (red d' hd').symm

-- Connecting the plans across changes of cut
omit [Serre.Available] in
theorem pal_of_safe (hl : v.Safe d l) (n : ℕ) (avoid : Face) :
    ∃ x, Pal (v.cut d l) n x ∧ Disjoint avoid x.shape := by
  obtain ⟨b, rfl, h, hb⟩ := hl.spark n avoid
  exact ⟨b.palette mainU, hb.abs_pal, h.symm⟩

include s

theorem at_cut (hd : v.Fresh d) (hl : v.Safe d l) (n : ℕ) :
    ∃ x i, R.Salaried (v.cut d l) n x i := by
  obtain ⟨x, hx, _⟩ := pal_of_safe hl n ∅
  exact ⟨x, s.seat (hd.cut hl.alcove) hx⟩

theorem at_rotate (hd : v.Fresh d) (hl : v.Safe d l) (hr : v.Safe d r) (h : l.Rotate r) (n : ℕ) :
    ∃ x i, R.Salaried (v.cut d l) n x i ∧ R.Salaried (v.cut d r) n x i := by
  obtain ⟨x, i, e⟩ := s.at_cut hd hl n
  refine ⟨x, i, e, s.tip e (.rotate _ _ _ _ h) (hd.cut hr.alcove) ?_⟩
  exact Ramp.Pal.mono (show Pal (v.cut d l) n x from e.pal) fun _ he =>
    he.relax fun _ => (Vista.rotate_fits h).mp

theorem at_wall (hd : v.Fresh d) (hl : v.Safe d l) (hr : v.Safe d r) (h : l.Wall r) (n : ℕ) :
    ∃ x i y j z k,
      R.Salaried (v.cut d l) n x i ∧ R.Salaried (v.cut d r) n y j ∧
      R.Salaried (v.wall d l r) n x i ∧ R.Salaried (v.wall d l r) n y j ∧
      R.Salaried (v.wall d l r) n z k ∧ x ≤ z ∧ y ≤ z := by
  obtain ⟨x, hx, _⟩ := pal_of_safe hl n ∅
  obtain ⟨y, hy, sep⟩ := pal_of_safe hr n x.shape
  have xl : Pal (v.wall d l r) n x :=
    Ramp.Pal.mono hx fun _ he => he.relax fun _ => Vista.wall_left
  have yr : Pal (v.wall d l r) n y :=
    Ramp.Pal.mono hy fun _ he => he.relax fun _ => Vista.wall_right
  have wall := hd.wall hl.alcove hr.alcove (.inr h)
  obtain ⟨i, e⟩ := s.seat wall xl
  obtain ⟨j, f⟩ := s.seat wall yr
  obtain ⟨k, g⟩ := s.seat wall (x := x.patch y) (Ramp.Pal.patch xl yr)
  exact ⟨x, i, y, j, _, k,
    s.tip e (.left _ _ _ _ h) (hd.cut hl.alcove) hx,
    s.tip f (.right _ _ _ _ h) (hd.cut hr.alcove) hy,
    e, f, g, Ramp.le_patch, Ramp.le_patch_right sep⟩

/-- Given local charges for a fresh donor, pull them onto a plain seat.
If compatible on each cut, unchanged under rotation, and shared via the
wall incidence, the resulting charge is independent of seat of measurement
and cut. -/
theorem recut (hd : v.Fresh d)
    (tax : Fold g.d.Leg → ∀ x i, (Hall R D x i).Obj → ℂ)
    (ch : ∀ {l x i}, v.Safe d l → R.Salaried (v.cut d l) n x i →
      IsCharge (C := (Hall R D x i).triCat) (tax l x i))
    (ok : ∀ {l x i y j}, v.Safe d l → R.Salaried (v.cut d l) n x i →
      R.Salaried (v.cut d l) n y j → x ≤ y →
      (R.absInc D (v.cut d l) x y i j).pull (tax l y j) = tax l x i)
    (rot : ∀ {l r x i}, v.Safe d l → v.Safe d r → l.Rotate r →
      R.Salaried (v.cut d l) n x i → R.Salaried (v.cut d r) n x i → tax l x i = tax r x i)
    (wall : ∀ {l r x i y j z k}, v.Safe d l → v.Safe d r → l.Wall r →
      R.Salaried (v.cut d l) n x i → R.Salaried (v.cut d r) n y j →
      R.Salaried (v.wall d l r) n x i → R.Salaried (v.wall d l r) n y j →
      R.Salaried (v.wall d l r) n z k → x ≤ z → y ≤ z →
      ∃ q, IsCharge (C := (Hall R D z k).triCat) q ∧
        (R.absInc D (v.wall d l r) x z i k).pull q = tax l x i ∧
        (R.absInc D (v.wall d l r) y z j k).pull q = tax r y j)
    (a : R.PaidAt v n z k) (hl : v.Safe d l) (hr : v.Safe d r)
    (e : R.Salaried (v.cut d l) n x i) (f : R.Salaried (v.cut d r) n y j) :
    (s.ride a (s.down e)).pull (tax l x i) = (s.ride a (s.down f)).pull (tax r y j) := by
  have ex (l) : ∃ q, v.Safe d l → ∀ {x i} (e : R.Salaried (v.cut d l) n x i),
      (s.ride a (s.down e)).pull (tax l x i) = q := by
    by_cases hl : v.Safe d l
    · obtain ⟨y, j, f⟩ := s.at_cut hd hl n
      exact ⟨_, fun _ {_ _} e => s.parallel (p := v.cut d l)
        (tax l) (ch hl) (ok hl) a e f⟩
    · exact ⟨0, fun h => (hl h).elim⟩
  choose q spec using ex
  rw [spec l hl e, spec r hr f]
  refine Vista.Safe.recut q ?_ ?_ hl hr
  · intro l r hl hr w
    obtain ⟨x, i, y, j, z, k, e, f, ex, ey, ez, hx, hy⟩ := s.at_wall hd hl hr w n
    obtain ⟨b, hb, sx, sy⟩ := wall hl hr w e f ex ey ez hx hy
    rw [← spec l hl e, ← spec r hr f, ← sx, ← sy]
    exact (s.via ex ez hx hb a).symm.trans (s.via ey ez hy hb a)
  · intro l r hl hr w
    obtain ⟨x, i, e, f⟩ := s.at_rotate hd hl hr w n
    rw [← spec l hl e, ← spec r hr f, rot hl hr w e f]

end Stairs
end OAI.NumberTheory.Langlands.ArithmeticShtukas.CapPay
